///|
/// Env::max_depth: the default for this target's stack.
let max_depth : Int32 = @kernel.default_max_depth

///|
/// Runs f (native: on a thread with a large stack).
fn on_stack(f : () -> Unit) -> Unit {
  f()
}
