// `-j` is native only (see main_other.mbt): these are never called.

///|
fn fork() -> Int32 {
  -1
}

///|
fn worker_fd() -> Int32 {
  abort("unsupported")
}

///|
fn write_parent(_b : Bytes, _len : Int32) -> Unit {
  abort("unsupported")
}

///|
fn read_fd(_fd : Int32, _b : Bytes, _cap : Int32) -> Int32 {
  abort("unsupported")
}

///|
fn close_fd(_fd : Int32) -> Unit {
  abort("unsupported")
}

///|
fn exit_now(_code : Int32) -> Unit {
  abort("unsupported")
}

///|
fn try_wait(_pid : Int32) -> Int32 {
  abort("unsupported")
}

///|
fn kill(_pid : Int32) -> Unit {
  abort("unsupported")
}

///|
fn sleep_ms(_ms : Int32) -> Unit {
  abort("unsupported")
}

///|
fn private_mb() -> Int32 {
  abort("unsupported")
}
