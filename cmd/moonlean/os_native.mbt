///|
extern "C" fn fork() -> Int32 = "moonlean_fork"

///|
extern "C" fn worker_fd() -> Int32 = "moonlean_worker_fd"

///|
#borrow(b)
extern "C" fn write_parent(b : Bytes, len : Int32) -> Unit = "moonlean_write"

///|
#borrow(b)
extern "C" fn read_fd(fd : Int32, b : Bytes, cap : Int32) -> Int32 = "moonlean_read"

///|
extern "C" fn close_fd(fd : Int32) -> Unit = "moonlean_close"

///|
extern "C" fn exit_now(code : Int32) -> Unit = "moonlean_exit"

///|
extern "C" fn try_wait(pid : Int32) -> Int32 = "moonlean_try_wait"

///|
extern "C" fn kill(pid : Int32) -> Unit = "moonlean_kill"

///|
extern "C" fn sleep_ms(ms : Int32) -> Unit = "moonlean_sleep_ms"

///|
extern "C" fn private_mb() -> Int32 = "moonlean_private_mb"
