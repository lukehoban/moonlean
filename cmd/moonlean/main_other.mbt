///|
fn main {
  let opts = parse_options()
  if opts.path == "-" || opts.path.has_suffix(".zst") {
    eprintln(
      "moonlean: stdin and .zst input are only supported by the native build",
    )
    @env.exit(2)
  }
  // Without native file IO the export is read whole, then fed to the
  // streaming checker in one piece.
  let c = Checker::new(opts)
  let text = @fs.read_file_to_bytes(opts.path) catch {
    _ => {
      cannot_read(opts.path)
      return
    }
  }
  c.feed(text, text.length())
  report(c.finish())
}

///|
/// Env::max_depth: the default for this target's stack.
let max_depth : Int32 = @kernel.default_max_depth

///|
/// Runs f (native: on a thread with a large stack).
fn on_stack(f : () -> Unit) -> Unit {
  f()
}
