///|
/// Command moonlean type checks a Lean 4 export file (lean4export NDJSON format).
///
///   moonlean [-v] [-k] [-j N] file.ndjson
///   moonlean [-v] [-k] [-j N] file.ndjson.zst
///   lean4export Mod | moonlean [-v] [-k] [-j N] -
///
/// The export is streamed, so it can be any size. With `-`, it is read from
/// stdin; a `.zst` file is decompressed with `zstd -dc` (native only, like
/// stdin), so neither needs the uncompressed export on disk.
///
/// With -k, declarations that fail to check are reported and skipped, and
/// checking continues. Declarations that then fail only because they use a
/// constant of a failed declaration are cascades: they are counted, and
/// listed with -v, but only the root causes are reported as errors and
/// listed at the end (see Summary). Declarations that MoonLean does not
/// support, such as unsafe ones, are skipped and reported, rather than
/// stopping the parse; their dependents fail as cascades. Any failure or skip
/// makes the exit status 1.
///
/// With -v, each declaration's name is printed to stderr before it is
/// checked, so a crash or hang can be traced to it, and `✓ name` to stdout
/// once it has passed.
///
/// With -j N (native only), definitions, theorems and opaques are checked by
/// up to N worker processes forked from the one that reads the export, which
/// share its environment copy-on-write (see Pool). Every declaration is still
/// checked once, against the constants that precede it. With -k, a failing
/// declaration is reported, but declarations depending on it are checked as
/// if it were valid (so they are not cascades).
priv struct Options {
  verbose : Bool
  keep_going : Bool
  jobs : Int32
  path : String
}

///|
fn usage() -> Options {
  eprintln("usage: moonlean [-v] [-k] [-j N] (file.ndjson | file.ndjson.zst | -)")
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
      [p, .. rest] if path is None && (p == "-" || !p.has_prefix("-")) => {
        path = Some(p)
        continue rest
      }
      _ => usage() |> ignore
    }
  }
  guard path is Some(path) else { usage() }
  { verbose, keep_going, jobs, path, }
}

///|
/// Checks declarations as the parser produces them, so that the export is
/// streamed: neither the input nor the declarations are kept.
priv struct Checker {
  opts : Options
  parser : @export.Parser
  env : @kernel.Env
  summary : Summary
  pool : Pool? // with -j
}

///|
fn Checker::new(opts : Options) -> Checker {
  let summary = Summary::new()
  // Keep only what later declarations can use: theorem values are dropped
  // once checked (and built again from the export's records if one has to be
  // unfolded). Not with -j, where theorems are trusted while the export is
  // read and checked afterwards, by workers sharing this process's memory.
  let drop_proofs = opts.jobs <= 1
  let parser = if opts.keep_going {
    @export.Parser::new(drop_proofs~, on_unsupported=u => {
      eprintln("skipped (unsupported): \{u.name}: \{u.reason}")
      summary.skip(u)
    })
  } else {
    @export.Parser::new(drop_proofs~)
  }
  let env = @kernel.Env::new(max_depth~)
  if drop_proofs {
    env.drop_theorem_values(n => parser.theorem_value(n))
  }
  {
    opts,
    parser,
    env,
    summary,
    pool: if opts.jobs > 1 {
      Some(Pool::new(opts.jobs))
    } else {
      None
    },
  }
}

///|
fn Checker::add(self : Checker, d : @kernel.Decl) -> Unit {
  let i = self.summary.total
  self.summary.total += 1
  if self.pool is Some(pool) && deferred(d) && !self.uses_failed(d) {
    pool.add(self.env, d) catch {
      KernelError(msg) => self.fail(i, d, msg)
    }
    return
  }
  if self.opts.verbose {
    eprintln("checking \{d.name()}")
  }
  self.env.add(d) catch {
    KernelError(msg) => {
      self.fail(i, d, msg)
      return
    }
  }
  if self.opts.verbose {
    println("✓ \{d.name()}")
  }
}

///|
/// Whether d refers to a constant of a declaration that failed. With -j, it
/// is then checked right away rather than trusted, so that it fails as it
/// would without -j, rather than its dependents.
fn Checker::uses_failed(self : Checker, d : @kernel.Decl) -> Bool {
  let failed = self.summary.root_of
  failed.length() > 0 &&
  d is Single(c) &&
  c.mentions(n => failed.contains(n)) is Some(_)
}

///|
/// Reports that declaration d, at index i of the export, failed with msg, and
/// stops unless -k is on.
fn Checker::fail(
  self : Checker,
  i : Int32,
  d : @kernel.Decl,
  msg : String,
) -> Unit {
  self.record(i, d, msg)
  if !self.opts.keep_going {
    if self.pool is Some(pool) {
      pool.stop()
    }
    @env.exit(1)
  }
}

///|
/// Records that declaration d, at index i of the export, failed with msg.
fn Checker::record(
  self : Checker,
  i : Int32,
  d : @kernel.Decl,
  msg : String,
) -> Unit {
  match self.summary.fail(i, d, msg) {
    None => eprintln("error: \{msg}")
    Some(root) =>
      if self.opts.verbose {
        eprintln("cascade: \{msg} (root cause: \{root})")
      }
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
    // Workers are forked from this thread, so they check on its stack too.
    if self.pool is Some(pool) {
      pool.finish(self)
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
