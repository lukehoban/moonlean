///|
fn main {
  let opts = parse_options()
  if opts.jobs > 1 && opts.shard is None {
    eprintln("nael: -j is only supported by the native build")
    @env.exit(2)
  }
  if opts.path == "-" || opts.path.has_suffix(".zst") {
    eprintln(
      "nael: stdin and .zst input are only supported by the native build",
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
  let (total, failed) = c.finish()
  finish_here(opts, total, failed)
}
