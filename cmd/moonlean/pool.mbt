///|
/// Parallel checking (`-j N`, native only), in two phases.
///
/// 1. One process reads the export and builds the environment. It checks
///    axioms, inductive types and quotients itself (they are cheap, and
///    generate constants), but adds definitions, theorems and opaques, where
///    nearly all the checking time goes, unchecked (`Env::add_trusted`).
/// 2. It then forks worker processes, at most N at a time, each of which
///    checks a batch of those declarations and exits. A worker shares the
///    environment with the parent copy-on-write, so it starts without parsing
///    or copying anything, and only the pages it writes to (reference counts,
///    new terms) are duplicated, until it exits. The parent writes nothing in
///    this phase.
///
/// `Env::check` checks each declaration against only the constants that
/// precede it in the export, as when checking sequentially. A worker reports
/// its failures through a pipe, as `Summary::shard_lines`.
priv struct Pool {
  jobs : Int32
  queue : Array[(@kernel.Decl, Int32)] // deferred declarations and their indices
  mut next : Int32 // queue[next:] is still to be checked
  retry : Array[(Int32, Int32)] // and so are these ranges of queue
  workers : Array[Worker]
  buf : FixedArray[Byte]
}

///|
priv struct Worker {
  pid : Int32
  fd : Int32 // its pipe
  out : @buffer.Buffer // what it wrote so far
  lo : Int32 // the batch is queue[lo:hi]
  hi : Int32
}

///|
/// Exit status of a worker that stopped early (see WORKER_MB).
const STOPPED = 3

///|
/// Batches get smaller towards the end, so that workers finish together, but
/// have at least MIN_BATCH declarations, to make up for starting a worker.
const MIN_BATCH = 64

///|
const MAX_BATCH = 4096

///|
/// A worker's memory grows as it touches more of the environment (even
/// reading an object writes its reference count, so the page is copied), and
/// with the terms it builds. Once it holds more than WORKER_MB of its own, it
/// stops after the current declaration, and a new worker takes over the rest
/// of its batch.
const WORKER_MB = 2048

///|
fn Pool::new(jobs : Int32) -> Pool {
  {
    jobs,
    queue: [],
    next: 0,
    retry: [],
    workers: [],
    buf: FixedArray::make(65536, b'\x00'),
  }
}

///|
/// Whether d is checked by a worker.
fn deferred(d : @kernel.Decl) -> Bool {
  d is Single({ kind: Defn(_, _) | Thm(_) | Opaque(_), .. })
}

///|
/// Adds a deferred declaration to the environment, unchecked.
fn Pool::add(
  self : Pool,
  env : @kernel.Env,
  d : @kernel.Decl,
) -> Unit raise @kernel.KernelError {
  let i = env.next_pos()
  env.add_trusted(d)
  self.queue.push((d, i))
}

///|
/// The next batch to check, if any.
fn Pool::batch(self : Pool) -> (Int32, Int32)? {
  let mut left = self.queue.length() - self.next
  for r in self.retry {
    left += r.1 - r.0
  }
  if left == 0 {
    return None
  }
  let n = @cmp.maximum(
    MIN_BATCH,
    @cmp.minimum(MAX_BATCH, left / (2 * self.jobs)),
  )
  if self.retry.pop() is Some((lo, hi)) {
    if hi - lo > n {
      self.retry.push((lo + n, hi))
      return Some((lo, lo + n))
    }
    return Some((lo, hi))
  }
  let lo = self.next
  self.next = @cmp.minimum(lo + n, self.queue.length())
  Some((lo, self.next))
}

///|
/// Checks the deferred declarations in workers, adding their failures to
/// c.summary.
fn Pool::finish(self : Pool, c : Checker) -> Unit {
  while true {
    self.reap(c)
    while self.workers.length() < self.jobs {
      guard self.batch() is Some((lo, hi)) else { break }
      let pid = fork()
      if pid == 0 {
        self.work(c, lo, hi)
      }
      if pid < 0 {
        eprintln("moonlean: cannot start a worker")
        self.stop()
      }
      self.workers.push({ pid, fd: worker_fd(), out: @buffer.Buffer(), lo, hi, })
    }
    if self.workers.length() == 0 {
      break
    }
    sleep_ms(1)
  }
}

///|
/// In a worker: checks the declarations in queue[lo:hi], writes the results
/// to the parent and exits.
fn Pool::work(self : Pool, c : Checker, lo : Int32, hi : Int32) -> Unit {
  // Only this worker's failures are reported; those found while reading the
  // export are kept, so that cascades are attributed to them.
  let s = c.summary
  s.failed = 0
  s.roots.clear()
  s.skipped.clear()
  s.cascades.clear()
  let mut status = 0
  let mut k = lo
  while k < hi {
    let (d, i) = self.queue[k]
    k += 1
    if c.opts.verbose {
      eprintln("checking \{d.name()}")
    }
    try c.env.check(d, i) catch {
      KernelError(msg) => {
        c.record(i, d, msg)
        if !c.opts.keep_going {
          status = 1
          break
        }
      }
    } noraise {
      _ => if c.opts.verbose { println("✓ \{d.name()}") }
    }
    if k < hi && private_mb() > WORKER_MB {
      status = STOPPED
      break
    }
  }
  let lines = ["checked: \{k - lo}", ..s.shard_lines()]
  let out = @utf8.encode(lines.join("\n") + "\n")
  write_parent(out, out.length())
  exit_now(status)
}

///|
/// Reads what the worker wrote so far, and returns whether it is all.
fn Pool::drain(self : Pool, w : Worker) -> Bool {
  while true {
    let n = read_fd(
      w.fd,
      self.buf.unsafe_reinterpret_as_bytes(),
      self.buf.length(),
    )
    if n < 0 {
      return false
    }
    if n == 0 {
      return true
    }
    w.out.write_bytesview(self.buf.unsafe_reinterpret_as_bytes()[:n])
  }
  false
}

///|
/// Reaps the workers that finished, and merges their results.
fn Pool::reap(self : Pool, c : Checker) -> Unit {
  let s = c.summary
  let mut i = 0
  while i < self.workers.length() {
    let w = self.workers[i]
    // A worker may block writing until its pipe is read.
    let at_end = self.drain(w)
    let status = if at_end { try_wait(w.pid) } else { -1 }
    if status < 0 {
      i += 1
      continue
    }
    self.workers.remove(i) |> ignore
    close_fd(w.fd)
    let mut checked = None
    for line in @utf8.decode_lossy(w.out.contents()).split("\n") {
      let line = line.to_owned()
      if line.has_prefix("checked: ") {
        checked = Some(@string.parse_int(line[9:]) catch { _ => 0 })
      } else {
        s.merge_line(line) |> ignore
      }
    }
    match (status, checked) {
      (0, Some(_)) => ()
      (STOPPED, Some(n)) => self.retry.push((w.lo + n, w.hi))
      // It reported a failing declaration and -k is off.
      (1, Some(_)) => self.stop()
      _ => {
        let n = w.hi - w.lo
        let (d, i) = self.queue[w.lo]
        let msg = "worker checking \{n} declarations from \{d.name()} crashed (status \{status})"
        eprintln("error: \{msg}")
        s.failed += 1
        s.roots.push((i, "\{d.name()} (\{msg})"))
        if !c.opts.keep_going {
          self.stop()
        }
      }
    }
  }
}

///|
/// Stops all workers and exits with failure.
fn Pool::stop(self : Pool) -> Unit {
  for w in self.workers {
    kill(w.pid)
  }
  @env.exit(1)
}

///|
/// Merges a line of a worker's shard_lines into this summary. Returns None
/// for any other line, and Some(true) for the `shard:` line, which comes last.
fn Summary::merge_line(self : Summary, line : String) -> Bool? {
  guard line.find(": ") is Some(i) else { return None }
  let rest = line.clamped_view(start=i + 2)
  guard rest.find(" ") is Some(j) else { return None }
  let count = @string.parse_int(rest.clamped_view(end=j)) catch {
    _ => return None
  }
  let arg = rest.clamped_view(start=j + 1).to_owned()
  match line.clamped_view(end=i) {
    "root" => self.roots.push((count, arg))
    "skipped" => self.skipped.push((count, arg))
    "cascades" =>
      self.cascades[arg] = self.cascades.get(arg).unwrap_or(0) + count
    "shard" => {
      // Every worker sees the whole export.
      self.total = count
      self.failed += @string.parse_int(arg) catch { _ => return None }
      return Some(true)
    }
    _ => return None
  }
  Some(false)
}
