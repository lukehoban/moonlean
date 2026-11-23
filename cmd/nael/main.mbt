///|
/// Command nael type checks a Lean 4 export file (lean4export NDJSON format).
///
///   nael [-v] [-k] file.ndjson
///
/// With -k, declarations that fail to check are reported and skipped, and
/// checking continues (declarations depending on them then fail too).
fn main {
  let args = @env.args()[1:].to_owned().filter(a => !a.has_suffix(".js"))
  let verbose = args.contains("-v")
  let keep_going = args.contains("-k")
  guard args.filter(a => a != "-v" && a != "-k") is [path] else {
    eprintln("usage: nael [-v] [-k] file.ndjson")
    @env.exit(2)
  }
  let text = @fs.read_file_to_string(path) catch {
    _ => {
      eprintln("cannot read \{path}")
      @env.exit(1)
    }
  }
  let decls = @export.parse(text) catch {
    ExportError(msg) => {
      eprintln("parse error: \{msg}")
      @env.exit(1)
    }
  }
  let env = @kernel.Env::new()
  let mut failed = 0
  for d in decls {
    env.add(d) catch {
      KernelError(msg) => {
        eprintln("error: \{msg}")
        if !keep_going {
          @env.exit(1)
        }
        failed += 1
        continue
      }
    }
    if verbose {
      println("✓ \{d.name()}")
    }
  }
  if failed > 0 {
    println("checked \{decls.length() - failed} declarations, \{failed} failed")
    @env.exit(1)
  }
  println("checked \{decls.length()} declarations")
}
