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
/// Streams the export in chunks through a Checker, so exports of any size
/// can be checked (the whole file would not even fit in a Bytes beyond 2 GiB).
async fn check(opts : Options) -> (Int32, Int32) {
  let c = Checker::new(opts)
  let f = @afs.open(opts.path, mode=ReadOnly) catch {
    _ => {
      cannot_read(opts.path)
      return (0, 0)
    }
  }
  // One buffer is reused for every chunk: the parser copies what it keeps.
  // Small files get a buffer of their own size (plus one byte, so the end of
  // the file is seen in the first chunk).
  let size = f.size() catch { _ => CHUNK.to_int64() }
  let size = if size < CHUNK.to_int64() { size.to_int() + 1 } else { CHUNK }
  let buf = FixedArray::make(size, b'\x00')
  let chunk = buf.unsafe_reinterpret_as_bytes()
  while true {
    let mut len = 0
    while len < size {
      let n = f.read_into(buf.mut_view(start=len, end=size)) catch {
        _ => {
          cannot_read(opts.path)
          0
        }
      }
      if n == 0 {
        break
      }
      len += n
    }
    if len > 0 {
      c.feed(chunk, len)
    }
    if len < size {
      break
    }
  }
  f.close()
  c.finish()
}

///|
/// Starts one worker process per shard and combines their results.
async fn run_jobs(opts : Options) -> Unit {
  let exe = @env.args()[0]
  let results : Array[(Int32, Int32)?] = Array::make(opts.jobs, None)
  @async.with_task_group(g => {
    for k in 0..<opts.jobs {
      g.spawn_bg(() => {
        let args = ["--shard", "\{k}/\{opts.jobs}"]
        if opts.verbose {
          args.push("-v")
        }
        if opts.keep_going {
          args.push("-k")
        }
        args.push(opts.path)
        let r = @process.run(exe, args, stdout=Collect, stderr=Inherit, accepted_exit_code=_ => {
          true
        })
        let out = r.stdout_text() catch { _ => "" }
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
