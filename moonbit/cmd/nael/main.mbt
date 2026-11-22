///|
/// Command nael type checks a Lean 4 export file (lean4export NDJSON format).
///
///   nael [-v] file.ndjson
fn main {
  let args = @env.args()[1:].to_owned().filter(a => !a.has_suffix(".js"))
  let verbose = args.contains("-v")
  guard args.filter(a => a != "-v") is [path] else {
    eprintln("usage: nael [-v] file.ndjson")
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
  for d in decls {
    env.add(d) catch {
      KernelError(msg) => {
        eprintln("error: \{msg}")
        @env.exit(1)
      }
    }
    if verbose {
      println("✓ \{d.name()}")
    }
  }
  println("checked \{decls.length()} declarations")
}
