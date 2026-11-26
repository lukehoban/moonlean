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
/// checking continues. Declarations that then fail only because they use a
/// constant of a failed declaration are cascades: they are counted, and
/// listed with -v, but only the root causes are reported as errors and
/// listed at the end (see Summary). Declarations that nael does not
/// support, such as unsafe ones, are skipped and reported, rather than
/// stopping the parse; their dependents fail as cascades. Any failure or skip
/// makes the exit status 1.
///
/// With -v, each declaration's name is printed to stderr before it is
/// checked, so a crash or hang can be traced to it, and `✓ name` to stdout
/// once it has passed.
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
  summary : Summary
}

///|
fn Checker::new(opts : Options) -> Checker {
  let summary = Summary::new()
  let parser = if opts.keep_going {
    @export.Parser::new(on_unsupported=u => {
      // Every -j worker sees every skip; the first one reports it.
      let reported = !(opts.shard is Some((k, _)) && k != 0)
      if reported {
        eprintln("skipped (unsupported): \{u.name}: \{u.reason}")
      }
      summary.skip(u, reported~)
    })
  } else {
    @export.Parser::new()
  }
  { opts, parser, env: @kernel.Env::new(max_depth~), summary, }
}

///|
fn Checker::add(self : Checker, d : @kernel.Decl) -> Unit {
  let opts = self.opts
  let s = self.summary
  let i = s.total
  let owned = match opts.shard {
    Some((k, n)) => i % n == k
    None => true
  }
  s.total += 1
  if opts.verbose && owned {
    eprintln("checking \{d.name()}")
  }
  try {
    if owned {
      self.env.add(d)
    } else {
      self.env.add_trusted(d)
    }
  } catch {
    KernelError(msg) => {
      // A declaration is reported by the worker that checks it.
      match s.fail(i, d, msg, reported=owned) {
        _ if !owned => ()
        None => eprintln("error: \{msg}")
        Some(root) =>
          if opts.verbose {
            eprintln("cascade: \{msg} (root cause: \{root})")
          }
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
  on_stack(() => {
    self.parser.feed(data, len~, d => self.add(d)) catch {
      ExportError(msg) => parse_error(msg)
    }
  })
}

///|
/// Finishes the export and returns the outcome.
fn Checker::finish(self : Checker) -> Summary {
  on_stack(() => {
    self.parser.finish(d => self.add(d)) catch {
      ExportError(msg) => parse_error(msg)
    }
  })
  self.summary
}

///|
fn cannot_read(path : String) -> Unit {
  eprintln("cannot read \{path}")
  @env.exit(1)
}

///|
fn report(s : Summary) -> Unit {
  for line in s.lines() {
    println(line)
  }
  if !s.ok() {
    @env.exit(1)
  }
}

///|
/// Reports the result of the checks in this process: the whole export, or
/// one shard of it.
fn finish_here(opts : Options, s : Summary) -> Unit {
  if opts.shard is Some(_) {
    // Read by the parent process (see run_jobs).
    for line in s.shard_lines() {
      println(line)
    }
    @env.exit(if s.ok() { 0 } else { 1 })
  }
  report(s)
}
