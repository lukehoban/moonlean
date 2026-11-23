///|
fn main {
  let opts = parse_options()
  if opts.jobs > 1 && opts.shard is None {
    eprintln("nael: -j is only supported by the native build")
    @env.exit(2)
  }
  run_here(opts)
}
