///|
/// Command nael-compare checks a solution export against a challenge export,
/// in the manner of leanprover/comparator:
///
///   nael-compare [--config comparator.json] [--theorems a,b] [--axioms x,y]
///                [--no-check] [-k] challenge.ndjson solution.ndjson
///   nael-compare --export-targets [--config comparator.json] [--theorems a,b] [--axioms x,y]
///
/// 1. Each theorem must have the same statement in both exports, and every
///    constant those statements depend on must be identical in both.
/// 2. The theorems may use only the allowed axioms (by default propext,
///    Classical.choice and Quot.sound).
/// 3. The solution must pass the kernel (skipped with --no-check; with -k,
///    failing declarations are reported and checking continues).
///
/// --config reads `theorem_names` and `permitted_axioms` from a comparator
/// config file. Export both modules with the same targets, which
/// --export-targets prints: the theorems, the allowed axioms and the kernel's
/// primitives.
priv struct Options {
  theorems : Array[String]
  axioms : Array[String]
  check : Bool
  keep_going : Bool
  export_targets : Bool
  paths : Array[String]
}

///|
fn usage() -> Options {
  eprintln(
    "usage: nael-compare [--config comparator.json] [--theorems a,b] [--axioms x,y] [--no-check] [-k] challenge.ndjson solution.ndjson\n" +
    "       nael-compare --export-targets [--config comparator.json] [--theorems a,b] [--axioms x,y]",
  )
  @env.exit(2)
}

///|
fn split_names(s : StringView) -> Array[String] {
  s.split(",").filter(n => n != "").map(n => n.to_owned()).collect()
}

///|
fn fail(msg : String) -> Options {
  eprintln("nael-compare: \{msg}")
  @env.exit(2)
}

///|
/// Reads `theorem_names` and `permitted_axioms` from a comparator config.
fn read_config(path : String) -> (Array[String], Array[String]?) {
  let text = @fs.read_file_to_string(path) catch {
    _ => {
      fail("cannot read \{path}") |> ignore
      ""
    }
  }
  let json = @json.parse(text) catch {
    _ => {
      fail("\{path}: invalid JSON") |> ignore
      Json::null()
    }
  }
  fn names(key : String) -> Array[String]? {
    guard json is Object(m) && m.get(key) is Some(v) else { None }
    guard v is Array(items) else {
      fail("\{path}: \{key} must be an array of names") |> ignore
      None
    }
    Some(
      items.map(item => {
        guard item is String(s) else {
          fail("\{path}: \{key} must be an array of names") |> ignore
          ""
        }
        s
      }),
    )
  }
  (names("theorem_names").unwrap_or([]), names("permitted_axioms"))
}

///|
fn parse_options() -> Options {
  let args = @env.args()[1:].to_owned().filter(a => !a.has_suffix(".js"))
  let theorems = []
  let mut axioms = None
  let mut check = true
  let mut keep_going = false
  let mut export_targets = false
  let paths = []
  for rest = args[:] {
    match rest {
      [] => break
      ["--config", path, .. rest] => {
        let (ts, axs) = read_config(path)
        theorems.append(ts)
        if axs is Some(_) {
          axioms = axs
        }
        continue rest
      }
      ["--theorems", names, .. rest] => {
        theorems.append(split_names(names))
        continue rest
      }
      ["--axioms", names, .. rest] => {
        axioms = Some(split_names(names))
        continue rest
      }
      ["--no-check", .. rest] => {
        check = false
        continue rest
      }
      ["-k", .. rest] => {
        keep_going = true
        continue rest
      }
      ["--export-targets", .. rest] => {
        export_targets = true
        continue rest
      }
      [p, .. rest] if !p.has_prefix("-") => {
        paths.push(p)
        continue rest
      }
      _ => usage() |> ignore
    }
  }
  if theorems.is_empty() {
    fail("no theorems given (use --theorems or --config)") |> ignore
  }
  if paths.length() != (if export_targets { 0 } else { 2 }) {
    usage() |> ignore
  }
  {
    theorems,
    axioms: axioms.unwrap_or(["propext", "Classical.choice", "Quot.sound"]),
    check,
    keep_going,
    export_targets,
    paths,
  }
}

///|
fn load(path : String) -> Array[@kernel.Decl] {
  let text = @fs.read_file_to_bytes(path) catch {
    _ => {
      eprintln("cannot read \{path}")
      @env.exit(1)
    }
  }
  @export.parse_bytes(text) catch {
    ExportError(msg) => {
      eprintln("\{path}: parse error: \{msg}")
      @env.exit(1)
    }
  }
}

///|
/// Adds the declarations to a fresh environment; returns how many failed.
fn kernel_check(decls : Array[@kernel.Decl], keep_going : Bool) -> Int32 {
  let env = @kernel.Env::new()
  let mut failed = 0
  for d in decls {
    env.add(d) catch {
      KernelError(msg) => {
        eprintln("error: \{msg}")
        failed += 1
        if !keep_going {
          return failed
        }
      }
    }
  }
  failed
}

///|
fn main {
  let opts = parse_options()
  if opts.export_targets {
    for n in @compare.export_targets(opts.theorems, opts.axioms) {
      println(n)
    }
    return
  }
  let challenge = @compare.Index::new(load(opts.paths[0]))
  let decls = load(opts.paths[1])
  let solution = @compare.Index::new(decls)
  let mut ok = true
  let errors = @compare.compare_statements(
    challenge,
    solution,
    opts.theorems,
    opts.axioms,
  )
  for e in errors {
    eprintln("statement: \{e}")
  }
  if errors.is_empty() {
    println(
      "statements: \{opts.theorems.length()} theorems match the challenge",
    )
  } else {
    ok = false
  }
  let (uses, errors) = @compare.audit_axioms(
    solution,
    opts.theorems,
    opts.axioms,
  )
  for u in uses {
    let axioms = if u.axioms.is_empty() {
      "no axioms"
    } else {
      u.axioms.join(", ")
    }
    println("axioms: \{u.theorem} uses \{axioms}")
  }
  for e in errors {
    eprintln("axioms: \{e}")
  }
  if !errors.is_empty() {
    ok = false
  }
  if opts.check {
    let failed = kernel_check(decls, opts.keep_going)
    if failed > 0 {
      eprintln("kernel: \{failed} declarations failed")
      ok = false
    } else {
      println("kernel: checked \{decls.length()} declarations")
    }
  }
  if !ok {
    println("rejected")
    @env.exit(1)
  }
  println("ok")
}
