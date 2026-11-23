///|
/// Command nael type checks a Lean 4 export file (lean4export NDJSON format).
///
///   nael [-v] [-k] [-j N] file.ndjson
///
/// With -k, declarations that fail to check are reported and skipped, and
/// checking continues (declarations depending on them then fail too).
///
/// With -j N (native only), checking is split across N worker processes,
/// each started as `nael --shard K/N`: every worker parses the export and adds
/// all declarations, but fully checks only those whose index is K mod N and
/// trusts the others (see Env::add_trusted). Every declaration is still fully
/// checked by exactly one worker, against the same preceding constants. Each
/// worker holds its own environment, so peak memory grows with N. If a
/// declaration fails, the other workers still trust it, so with -k only
/// dependents in the failing worker's own shard are reported as failing.
priv struct Options {
  verbose : Bool
  keep_going : Bool
  jobs : Int32
  shard : (Int32, Int32)? // (k, n)
  path : String
}

///|
fn usage() -> Options {
  eprintln("usage: nael [-v] [-k] [-j N] file.ndjson")
  @env.exit(2)
}

///|
fn parse_count(s : StringView) -> Int32 {
  let n = @string.parse_int(s) catch { _ => usage().jobs }
  if n < 1 {
    usage().jobs
  } else {
    n
  }
}

///|
fn parse_options() -> Options {
  let args = @env.args()[1:].to_owned().filter(a => !a.has_suffix(".js"))
  let mut verbose = false
  let mut keep_going = false
  let mut jobs = 1
  let mut shard = None
  let mut path = None
  for rest = args[:] {
    match rest {
      [] => break
      ["-v", .. rest] => {
        verbose = true
        continue rest
      }
      ["-k", .. rest] => {
        keep_going = true
        continue rest
      }
      ["-j", n, .. rest] => {
        jobs = parse_count(n)
        continue rest
      }
      ["--shard", s, .. rest] => {
        guard s.split("/").collect() is [k, n] else { usage() |> ignore }
        let k = @string.parse_int(k) catch { _ => -1 }
        let n = parse_count(n)
        if k < 0 || k >= n {
          usage() |> ignore
        }
        shard = Some((k, n))
        continue rest
      }
      [p, .. rest] if path is None && !p.has_prefix("-") => {
        path = Some(p)
        continue rest
      }
      _ => usage() |> ignore
    }
  }
  guard path is Some(path) else { usage() }
  { verbose, keep_going, jobs, shard, path, }
}

///|
/// Checks the export (or one shard of it) and returns the number of
/// declarations and how many failed.
fn check(opts : Options) -> (Int32, Int32) {
  let text = @fs.read_file_to_bytes(opts.path) catch {
    _ => {
      eprintln("cannot read \{opts.path}")
      @env.exit(1)
    }
  }
  let decls = @export.parse_bytes(text) catch {
    ExportError(msg) => {
      eprintln("parse error: \{msg}")
      @env.exit(1)
    }
  }
  let env = @kernel.Env::new()
  let mut failed = 0
  for i, d in decls {
    let owned = match opts.shard {
      Some((k, n)) => i % n == k
      None => true
    }
    try {
      if owned {
        env.add(d)
      } else {
        env.add_trusted(d)
      }
    } catch {
      KernelError(msg) => {
        // A declaration is reported by the worker that checks it.
        if owned {
          eprintln("error: \{msg}")
          failed += 1
        }
        if !opts.keep_going {
          @env.exit(1)
        }
        continue
      }
    }
    if opts.verbose && owned {
      println("✓ \{d.name()}")
    }
  }
  (decls.length(), failed)
}

///|
fn report(total : Int32, failed : Int32) -> Unit {
  if failed > 0 {
    println("checked \{total - failed} declarations, \{failed} failed")
    @env.exit(1)
  }
  println("checked \{total} declarations")
}

///|
/// Runs the checks in this process: the whole export, or one shard of it.
fn run_here(opts : Options) -> Unit {
  let (total, failed) = check(opts)
  if opts.shard is Some(_) {
    // Read by the parent process (see run_jobs).
    println("shard: \{total} \{failed}")
    @env.exit(if failed > 0 { 1 } else { 0 })
  }
  report(total, failed)
}
