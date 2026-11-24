///|
/// Command nael type checks a Lean 4 export file (lean4export NDJSON format).
///
///   nael [-v] [-k] [-j N] file.ndjson
///   nael [-v] [-k] [-j N] file.ndjson.zst
///   lean4export Mod | nael [-v] [-k] [-j N] -
///
/// The export is streamed, so it can be any size. With `-`, it is read from
/// stdin; a `.zst` file is decompressed with `zstd -dc` (native only, like
/// stdin), so neither needs the uncompressed export on disk.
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
/// With stdin, the parent reads it once and passes it on to every worker; a
/// `.zst` file is decompressed by each worker.
priv struct Options {
  verbose : Bool
  keep_going : Bool
  jobs : Int32
  shard : (Int32, Int32)? // (k, n)
  path : String
}

///|
fn usage() -> Options {
  eprintln("usage: nael [-v] [-k] [-j N] (file.ndjson | file.ndjson.zst | -)")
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
      [p, .. rest] if path is None && (p == "-" || !p.has_prefix("-")) => {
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
/// Checks declarations as the parser produces them, so that the export is
/// streamed: neither the input nor the declarations are kept.
priv struct Checker {
  opts : Options
  parser : @export.Parser
  env : @kernel.Env
  mut total : Int32
  mut failed : Int32
}

///|
fn Checker::new(opts : Options) -> Checker {
  {
    opts,
    parser: @export.Parser::new(),
    env: @kernel.Env::new(),
    total: 0,
    failed: 0,
  }
}

///|
fn Checker::add(self : Checker, d : @kernel.Decl) -> Unit {
  let opts = self.opts
  let owned = match opts.shard {
    Some((k, n)) => self.total % n == k
    None => true
  }
  self.total += 1
  try {
    if owned {
      self.env.add(d)
    } else {
      self.env.add_trusted(d)
    }
  } catch {
    KernelError(msg) => {
      // A declaration is reported by the worker that checks it.
      if owned {
        eprintln("error: \{msg}")
        self.failed += 1
      }
      if !opts.keep_going {
        @env.exit(1)
      }
      return
    }
  }
  if opts.verbose && owned {
    println("✓ \{d.name()}")
  }
}

///|
fn parse_error(msg : String) -> Unit {
  eprintln("parse error: \{msg}")
  @env.exit(1)
}

///|
/// Parses and checks the next data[:len] bytes of the export.
fn Checker::feed(self : Checker, data : Bytes, len : Int32) -> Unit {
  self.parser.feed(data, len~, d => self.add(d)) catch {
    ExportError(msg) => parse_error(msg)
  }
}

///|
/// Finishes the export and returns the number of declarations and how many
/// failed.
fn Checker::finish(self : Checker) -> (Int32, Int32) {
  self.parser.finish(d => self.add(d)) catch {
    ExportError(msg) => parse_error(msg)
  }
  (self.total, self.failed)
}

///|
fn cannot_read(path : String) -> Unit {
  eprintln("cannot read \{path}")
  @env.exit(1)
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
/// Reports the result of the checks in this process: the whole export, or
/// one shard of it.
fn finish_here(opts : Options, total : Int32, failed : Int32) -> Unit {
  if opts.shard is Some(_) {
    // Read by the parent process (see run_jobs).
    println("shard: \{total} \{failed}")
    @env.exit(if failed > 0 { 1 } else { 0 })
  }
  report(total, failed)
}
