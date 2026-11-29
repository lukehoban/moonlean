///|
async fn main {
  let opts = parse_options()
  report(check(opts))
}

///|
/// The size of the chunks the export is read in.
const CHUNK = 16777216

///|
/// Reads the next chunk from r into buf, returning its length: buf is filled
/// unless the input ends (0 at the end).
async fn[R : @io.BinaryReader] fill(
  r : R,
  buf : FixedArray[Byte],
  path : String,
) -> Int32 {
  let mut len = 0
  while len < buf.length() {
    let n = r.read_into(buf.mut_view(start=len)) catch {
      _ => {
        cannot_read(path)
        0
      }
    }
    if n == 0 {
      break
    }
    len += n
  }
  len
}

///|
/// Feeds all of r to the checker, size bytes at a time.
async fn[R : @io.BinaryReader] stream(
  c : Checker,
  r : R,
  size : Int32,
  path : String,
) -> Unit {
  // One buffer is reused for every chunk: the parser copies what it keeps.
  let buf = FixedArray::make(size, b'\x00')
  let chunk = buf.unsafe_reinterpret_as_bytes()
  while true {
    let len = fill(r, buf, path)
    if len > 0 {
      c.feed(chunk, len)
    }
    if len < size {
      break
    }
  }
}

///|
/// Streams the export in chunks through a Checker, so exports of any size
/// can be checked (the whole file would not even fit in a Bytes beyond 2 GiB).
/// The export is read from a file, from stdin (`-`), or, for a `.zst` file,
/// from `zstd -dc`.
async fn check(opts : Options) -> Summary {
  let c = Checker::new(opts)
  let path = opts.path
  if path == "-" {
    stream(c, @stdio.stdin, CHUNK, "stdin")
  } else if path.has_suffix(".zst") {
    @async.with_task_group(g => {
      let p = @process.spawn(
        g,
        "zstd",
        ["-dcq", "--", path],
        stdout=Collect,
        stderr=Inherit,
      ) catch {
        _ => {
          eprintln("cannot run zstd to decompress \{path}")
          @env.exit(1)
        }
      }
      stream(c, p.stdout, CHUNK, path)
      if p.wait() != 0 {
        cannot_read(path)
      }
    })
  } else {
    let f = @afs.open(path, mode=ReadOnly) catch {
      _ => {
        cannot_read(path)
        return Summary::new()
      }
    }
    // Small files get a buffer of their own size (plus one byte, so the end
    // of the file is seen in the first chunk).
    let size = f.size() catch { _ => CHUNK.to_int64() }
    let size = if size < CHUNK.to_int64() { size.to_int() + 1 } else { CHUNK }
    stream(c, f, size, path)
    f.close()
  }
  c.finish()
}

///|
/// Checking runs on a thread with a 1 GiB stack (only the part that is used
/// is allocated), so that much deeper terms can be checked than with the
/// default 8 MB stack.
const STACK_SIZE : Int64 = 1073741824

///|
/// Env::max_depth with that stack. Each level takes a few hundred bytes of
/// stack, so 200,000 leaves a wide margin, and Init and Std need about 6,200.
let max_depth : Int32 = 200000

///|
let on_stack_fn : Ref[(() -> Unit)?] = { val: None, }

///|
extern "C" fn run_with_stack_ffi(
  size : Int64,
  f : FuncRef[() -> Int32],
) -> Int32 = "moonlean_run_with_stack"

///|
/// Runs f on a thread with a STACK_SIZE stack and waits for it to finish.
fn on_stack(f : () -> Unit) -> Unit {
  on_stack_fn.val = Some(f)
  let r = run_with_stack_ffi(STACK_SIZE, () => {
    if on_stack_fn.val is Some(f) {
      f()
    }
    0
  })
  on_stack_fn.val = None
  if r != 0 {
    eprintln("moonlean: cannot start the checking thread (error \{r})")
    @env.exit(1)
  }
}
