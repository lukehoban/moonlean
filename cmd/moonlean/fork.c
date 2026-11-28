// Process primitives for `moonlean -j` (native only): forked workers share the
// parent's environment copy-on-write and report their results through pipes.
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/wait.h>
#include <unistd.h>
#ifdef __APPLE__
#include <mach/mach.h>
#elif defined(__linux__)
#include <time.h>
#endif

// The pipe a worker writes its results to, and the end the parent reads.
static int moonlean_out = -1;
static int moonlean_in = -1;

// Forks a worker with a pipe to the parent: returns the worker's pid (0 in
// the worker, -1 on failure); moonlean_worker_fd is then the parent's end.
int32_t moonlean_fork(void) {
  int fds[2];
  if (pipe(fds) != 0) return -1;
  // Otherwise buffered output would be written by both processes.
  fflush(stdout);
  fflush(stderr);
  pid_t p = fork();
  if (p == 0) {
    close(fds[0]);
    moonlean_out = fds[1];
    return 0;
  }
  close(fds[1]);
  if (p < 0) {
    close(fds[0]);
    return -1;
  }
  fcntl(fds[0], F_SETFL, O_NONBLOCK);
  moonlean_in = fds[0];
  return (int32_t)p;
}

int32_t moonlean_worker_fd(void) { return moonlean_in; }

// In a worker: writes b[:len] to the parent.
void moonlean_write(uint8_t *b, int32_t len) {
  while (len > 0) {
    ssize_t n = write(moonlean_out, b, (size_t)len);
    if (n < 0) {
      if (errno == EINTR) continue;
      return;
    }
    b += n;
    len -= (int32_t)n;
  }
}

// Reads what is available from fd into b[:cap]: the number of bytes read, 0
// at the end, or -1 if nothing is available yet.
int32_t moonlean_read(int32_t fd, uint8_t *b, int32_t cap) {
  for (;;) {
    ssize_t n = read(fd, b, (size_t)cap);
    if (n >= 0) return (int32_t)n;
    if (errno == EINTR) continue;
    if (errno == EAGAIN || errno == EWOULDBLOCK) return -1;
    return 0;
  }
}

void moonlean_close(int32_t fd) { close(fd); }

// Exits a worker without running the parent's exit handlers.
void moonlean_exit(int32_t code) {
  fflush(stdout);
  fflush(stderr);
  _exit(code);
}

// -1 while pid runs; then its exit code, or 128 + the signal that killed it.
int32_t moonlean_try_wait(int32_t pid) {
  int status;
  pid_t r = waitpid((pid_t)pid, &status, WNOHANG);
  if (r == 0) return -1;
  if (r < 0) return 255;
  if (WIFEXITED(status)) return WEXITSTATUS(status);
  if (WIFSIGNALED(status)) return 128 + WTERMSIG(status);
  return 255;
}

void moonlean_kill(int32_t pid) { kill((pid_t)pid, SIGKILL); }

void moonlean_sleep_ms(int32_t ms) { usleep((useconds_t)ms * 1000); }

// The memory this process does not share with others (pages it wrote since
// it was forked, and its own allocations), in MB, or -1 if unknown.
#ifdef __APPLE__
int32_t moonlean_private_mb(void) {
  task_vm_info_data_t info;
  mach_msg_type_number_t n = TASK_VM_INFO_COUNT;
  if (task_info(mach_task_self(), TASK_VM_INFO, (task_info_t)&info, &n) != KERN_SUCCESS)
    return -1;
  return (int32_t)(info.phys_footprint >> 20);
}
#elif defined(__linux__)
int32_t moonlean_private_mb(void) {
  // Reading smaps_rollup walks the page tables, so do it at most every 50 ms.
  static int32_t last = -1;
  static struct timespec then;
  struct timespec now;
  clock_gettime(CLOCK_MONOTONIC, &now);
  if (last >= 0 && (now.tv_sec - then.tv_sec) * 1000 + (now.tv_nsec - then.tv_nsec) / 1000000 < 50)
    return last;
  then = now;
  FILE *f = fopen("/proc/self/smaps_rollup", "r");
  if (!f) return -1;
  char line[256];
  long kb = 0, v;
  while (fgets(line, sizeof line, f)) {
    if (sscanf(line, "Private_Clean: %ld", &v) == 1 || sscanf(line, "Private_Dirty: %ld", &v) == 1 ||
        sscanf(line, "Swap: %ld", &v) == 1)
      kb += v;
  }
  fclose(f);
  return last = (int32_t)(kb >> 10);
}
#else
int32_t moonlean_private_mb(void) { return -1; }
#endif
