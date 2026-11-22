///|
/// Command nael type checks a Lean 4 export file (lean4export NDJSON format).
///
///   nael [-v] file.ndjson
fn main {
  let args = @env.args()[1:].to_owned().filter(a => !a.has_suffix(".js"))
  let verbose = args.contains("-v")
  guard args.filter(a => a != "-v") is [path] else {
    eprintln("usage: nael [-v] file.ndjson")
    exit(2)
  }
  let decls = @export.parse(read_file(path)) catch {
    ExportError(msg) => {
      eprintln("parse error: \{msg}")
      exit(1)
    }
  }
  let env = @kernel.Env::new()
  for d in decls {
    env.add(d) catch {
      KernelError(msg) => {
        eprintln("error: \{msg}")
        exit(1)
      }
    }
    if verbose {
      println("✓ \{d.name()}")
    }
  }
  println("checked \{decls.length()} declarations")
}

///|
extern "js" fn read_file(path : String) -> String =
  #|(p) => process.getBuiltinModule('fs').readFileSync(p, 'utf8')

///|
extern "js" fn eprintln(msg : String) -> Unit =
  #|(s) => console.error(s)

///|
extern "js" fn exit_js(code : Int32) -> Unit =
  #|(c) => process.exit(c)

///|
fn[T] exit(code : Int32) -> T {
  exit_js(code)
  panic()
}
