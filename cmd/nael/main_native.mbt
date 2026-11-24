///|
async fn main {
  let opts = parse_options()
  if opts.jobs <= 1 || opts.shard is Some(_) {
    let (total, failed) = check(opts)
    finish_here(opts, total, failed)
    return
  }
  run_jobs(opts)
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
async fn check(opts : Options) -> (Int32, Int32) {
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
        return (0, 0)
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
/// Starts one worker process per shard and combines their results. With
/// stdin as the input, the parent reads it once and passes every chunk on to
/// all workers.
async fn run_jobs(opts : Options) -> Unit {
  let exe = @env.args()[0]
  let tee = opts.path == "-"
  let results : Array[(Int32, Int32)?] = Array::make(opts.jobs, None)
  @async.with_task_group(g => {
    let workers = []
    for k in 0..<opts.jobs {
      let args = ["--shard", "\{k}/\{opts.jobs}"]
      if opts.verbose {
        args.push("-v")
      }
      if opts.keep_going {
        args.push("-k")
      }
      args.push(opts.path)
      let p = @process.spawn(
        g,
        exe,
        args,
        stdin=if tee { FeedFromParent } else { Empty },
        stdout=Collect,
        stderr=Inherit,
      )
      workers.push(p)
      g.spawn_bg(() => {
        let out = p.stdout.text.read_all() catch { _ => "" }
        p.wait() |> ignore
        for line in out.split("\n") {
          if line.has_prefix("shard: ") {
            let parts = line[7:].split(" ").collect()
            if parts is [t, f] {
              results[k] = Some((@string.parse_int(t), @string.parse_int(f)))
            }
          } else if line != "" {
            println(line)
          }
        }
      })
    }
    if tee {
      g.spawn_bg(() => {
        let buf = FixedArray::make(CHUNK, b'\x00')
        let chunk = buf.unsafe_reinterpret_as_bytes()
        // A worker that stopped early (it reports why) gets no more input.
        let live = Array::make(workers.length(), true)
        while true {
          let len = fill(@stdio.stdin, buf, "stdin")
          if len > 0 {
            for k, p in workers {
              if live[k] {
                p.stdin.write(chunk[:len]) catch {
                  _ => live[k] = false
                }
              }
            }
          }
          if len < CHUNK {
            break
          }
        }
        for p in workers {
          p.stdin.close()
        }
      })
    }
  })
  let mut total = 0
  let mut failed = 0
  for r in results {
    guard r is Some((t, f)) else {
      // The worker stopped early: it reported the error itself.
      @env.exit(1)
    }
    total = t
    failed += f
  }
  report(total, failed)
}
