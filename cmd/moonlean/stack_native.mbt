///|
/// Checking runs on a thread with a 1 GiB stack (only the part that is used
/// is allocated), so that much deeper terms can be checked than with the
/// default 8 MB stack.
const STACK_SIZE : Int64 = 1073741824

///|
/// Env::max_depth with that stack. Each level takes a few hundred bytes of
/// stack, so 200,000 leaves a wide margin, and Init and Std need about 6,200.
let max_depth : Int32 = 200000

///|
let on_stack_fn : Ref[(() -> Unit)?] = { val: None, }

///|
extern "C" fn run_with_stack_ffi(
  size : Int64,
  f : FuncRef[() -> Int32],
) -> Int32 = "moonlean_run_with_stack"

///|
/// Runs f on a thread with a STACK_SIZE stack and waits for it to finish.
fn on_stack(f : () -> Unit) -> Unit {
  on_stack_fn.val = Some(f)
  let r = run_with_stack_ffi(STACK_SIZE, () => {
    if on_stack_fn.val is Some(f) {
      f()
    }
    0
  })
  on_stack_fn.val = None
  if r != 0 {
    eprintln("moonlean: cannot start the checking thread (error \{r})")
    @env.exit(1)
  }
}
