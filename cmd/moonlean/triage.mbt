///|
/// The outcome of checking an export (or, with -j, one shard of it), with the
/// failing declarations sorted into root causes and cascades. A cascade is a
/// declaration that failed only because it uses a constant of a declaration
/// that failed before it: it is attributed to the root cause of that
/// declaration. With -k, one root cause can make thousands of declarations
/// fail, and the root causes are what needs fixing. A declaration that is
/// skipped because MoonLean does not support it (see Summary::skip) is treated
/// like a root cause, but counted separately.
priv struct Summary {
  mut total : Int32
  mut failed : Int32
  roots : Array[(Int32, String)] // (index in the export, name)
  skipped : Array[(Int32, String)] // (index of the next declaration, name)
  cascades : Map[String, Int32] // root cause -> number of its cascades
  // The constants of the failed declarations -> their root causes.
  root_of : Map[String, String]
}

///|
fn Summary::new() -> Summary {
  { total: 0, failed: 0, roots: [], skipped: [], cascades: {}, root_of: {}, }
}

///|
/// The constant that the declaration named name failed to find, if that is
/// why it failed.
fn missing_constant(name : String, msg : String) -> String? {
  let prefix = "\{name}: unknown constant "
  if msg.has_prefix(prefix) {
    Some(msg.clamped_view(start=prefix.length()).to_owned())
  } else {
    None
  }
}

///|
/// Records that declaration d, at index i of the export, failed with msg, and
/// returns its root cause if it is a cascade. A failure that is not reported
/// here (one that another -j worker reports) only serves to attribute
/// cascades.
fn Summary::fail(
  self : Summary,
  i : Int32,
  d : @kernel.Decl,
  msg : String,
  reported~ : Bool = true,
) -> String? {
  let root = missing_constant(d.name(), msg).bind(c => self.root_of.get(c))
  for n in d.constants() {
    self.root_of[n] = root.unwrap_or(d.name())
  }
  if reported {
    self.failed += 1
    match root {
      Some(r) => self.cascades[r] = self.cascades.get(r).unwrap_or(0) + 1
      None => self.roots.push((i, d.name()))
    }
  }
  root
}

///|
/// Records that the unsupported declaration u was skipped, so that the
/// declarations that use its constants fail as its cascades. As with
/// Summary::fail, a skip that is not reported only serves to attribute
/// cascades.
fn Summary::skip(
  self : Summary,
  u : @export.Unsupported,
  reported~ : Bool = true,
) -> Unit {
  for n in u.constants {
    self.root_of[n] = u.name
  }
  if reported {
    self.skipped.push((self.total, u.name))
  }
}

///|
/// Whether every declaration was checked, and passed.
fn Summary::ok(self : Summary) -> Bool {
  self.failed == 0 && self.skipped.is_empty()
}

///|
fn plural(n : Int32, word : String) -> String {
  if n == 1 {
    "1 \{word}"
  } else {
    "\{n} \{word}s"
  }
}

///|
/// The report for a whole export: the root causes, in export order, and the
/// counts.
fn Summary::lines(self : Summary) -> Array[String] {
  let skipped = if self.skipped.is_empty() {
    ""
  } else {
    ", \{self.skipped.length()} skipped (unsupported)"
  }
  if self.failed == 0 {
    return ["checked \{self.total} declarations\{skipped}"]
  }
  let causes = [
    ..self.roots.map(r => (r.0, 1, r.1, "root cause")),
    ..self.skipped.map(r => (r.0, 0, r.1, "skipped")),
  ]
  causes.sort_by_key(r => (r.0, r.1))
  let lines = causes.map(r => {
    match self.cascades.get(r.2) {
      Some(c) => "\{r.3}: \{r.2} (\{plural(c, "cascade")})"
      None => "\{r.3}: \{r.2}"
    }
  })
  let roots = self.roots.length()
  let cascades = self.failed - roots
  lines.push(
    "checked \{self.total - self.failed} declarations, \{self.failed} failed " +
    "(\{plural(roots, "root cause")}, \{plural(cascades, "cascade")})\{skipped}",
  )
  lines
}

///|
/// The result of one -j worker, as printed for the parent process (see
/// Summary::merge_line, native only), ending with the line `shard: total failed`.
fn Summary::shard_lines(self : Summary) -> Array[String] {
  let lines = self.roots.map(r => "root: \{r.0} \{r.1}")
  for r in self.skipped {
    lines.push("skipped: \{r.0} \{r.1}")
  }
  for r, c in self.cascades {
    lines.push("cascades: \{c} \{r}")
  }
  lines.push("shard: \{self.total} \{self.failed}")
  lines
}
