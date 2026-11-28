#include <pthread.h>
#include <stdint.h>

typedef int32_t (*moonlean_fn)(void);

static void *moonlean_run(void *f) {
  ((moonlean_fn)f)();
  return NULL;
}

// Runs f on a new thread with a stack of the given size and waits for it.
// Returns 0, or an error number if the thread could not be started.
int32_t moonlean_run_with_stack(int64_t size, moonlean_fn f) {
  pthread_attr_t attr;
  pthread_t t;
  int r = pthread_attr_init(&attr);
  if (r) return r;
  r = pthread_attr_setstacksize(&attr, (size_t)size);
  if (!r) r = pthread_create(&t, &attr, moonlean_run, (void *)f);
  pthread_attr_destroy(&attr);
  if (r) return r;
  return pthread_join(t, NULL);
}
