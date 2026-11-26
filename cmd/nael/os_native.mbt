///|
extern "C" fn fork() -> Int32 = "nael_fork"

///|
extern "C" fn worker_fd() -> Int32 = "nael_worker_fd"

///|
#borrow(b)
extern "C" fn write_parent(b : Bytes, len : Int32) -> Unit = "nael_write"

///|
#borrow(b)
extern "C" fn read_fd(fd : Int32, b : Bytes, cap : Int32) -> Int32 = "nael_read"

///|
extern "C" fn close_fd(fd : Int32) -> Unit = "nael_close"

///|
extern "C" fn exit_now(code : Int32) -> Unit = "nael_exit"

///|
extern "C" fn try_wait(pid : Int32) -> Int32 = "nael_try_wait"

///|
extern "C" fn kill(pid : Int32) -> Unit = "nael_kill"

///|
extern "C" fn sleep_ms(ms : Int32) -> Unit = "nael_sleep_ms"

///|
extern "C" fn private_mb() -> Int32 = "nael_private_mb"
