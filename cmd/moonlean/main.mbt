///|
/// Command moonlean type checks a Lean 4 export file (lean4export NDJSON format).
///
///   moonlean [-v] [-k] file.ndjson
///   moonlean [-v] [-k] file.ndjson.zst
///   lean4export Mod | moonlean [-v] [-k] -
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
priv struct Options {
  verbose : Bool
  keep_going : Bool
  path : String
}

///|
fn usage() -> Options {
  eprintln("usage: moonlean [-v] [-k] (file.ndjson | file.ndjson.zst | -)")
  @env.exit(2)
}

///|
fn parse_options() -> Options {
  let args = @env.args()[1:].to_owned().filter(a => !a.has_suffix(".js"))
  let mut verbose = false
  let mut keep_going = false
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
      [p, .. rest] if path is None && (p == "-" || !p.has_prefix("-")) => {
        path = Some(p)
        continue rest
      }
      _ => usage() |> ignore
    }
  }
  guard path is Some(path) else { usage() }
  { verbose, keep_going, path, }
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
  // Keep only what later declarations can use: theorem values are dropped
  // once checked (and built again from the export's records if one has to be
  // unfolded).
  let parser = if opts.keep_going {
    @export.Parser::new(drop_proofs=true, on_unsupported=u => {
      eprintln("skipped (unsupported): \{u.name}: \{u.reason}")
      summary.skip(u)
    })
  } else {
    @export.Parser::new(drop_proofs=true)
  }
  let env = @kernel.Env::new(max_depth~)
  env.drop_theorem_values(n => parser.theorem_value(n))
  { opts, parser, env, summary, }
}

///|
/// Checks declaration d. A failure is reported, and stops the check unless
/// -k is on.
fn Checker::add(self : Checker, d : @kernel.Decl) -> Unit {
  let i = self.summary.total
  self.summary.total += 1
  if self.opts.verbose {
    eprintln("checking \{d.name()}")
  }
  self.env.add(d) catch {
    KernelError(msg) => {
      match self.summary.fail(i, d, msg) {
        None => eprintln("error: \{msg}")
        Some(root) =>
          if self.opts.verbose {
            eprintln("cascade: \{msg} (root cause: \{root})")
          }
      }
      if !self.opts.keep_going {
        @env.exit(1)
      }
      return
    }
  }
  if self.opts.verbose {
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
