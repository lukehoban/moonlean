///|
async fn main {
  let opts = parse_options()
  if opts.jobs <= 1 || opts.shard is Some(_) {
    run_here(opts)
    return
  }
  run_jobs(opts)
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
