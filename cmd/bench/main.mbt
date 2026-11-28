///|
/// Command bench reports how long MoonLean takes to read, parse and check an export file.
///
///   bench file.ndjson
fn main {
  guard @env.args()[1:].to_owned().filter(a => !a.has_suffix(".js")) is [path] else {
    eprintln("usage: bench file.ndjson")
    @env.exit(2)
  }
  let start = @env.now()
  let text = try! @fs.read_file_to_bytes(path)
  let read = @env.now()
  let decls = try! @export.parse_bytes(text)
  let parsed = @env.now()
  let env = @kernel.Env::new()
  for d in decls {
    try! env.add(d)
  }
  let checked = @env.now()
  println(
    "read \{read - start} ms, parse \{parsed - read} ms, check \{checked - parsed} ms, \{decls.length()} declarations",
  )
}
