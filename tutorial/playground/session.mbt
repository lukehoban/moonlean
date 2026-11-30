// The playground's state and its entry points (exported to JavaScript, see
// moon.pkg): a kernel environment holding the exports loaded as the
// prelude, and `run`, which checks a program on top of it.

///|
/// Browsers' stacks hold a few hundred nested kernel calls.
let env : Ref[@kernel.Env] = Ref(@kernel.Env::new(max_depth=360))

///|
let depth_limit : Ref[Int32] = Ref(360)

///|
/// Constants belonging to the prelude: `run` removes any constant not in it.
let prelude_consts : Ref[Set[String]] = Ref(Set([]))

///|
fn restore_prelude(e : @kernel.Env) -> Unit {
  let drop = []
  for n, _ in e.consts {
    if !prelude_consts.val.contains(n) {
      drop.push(n)
    }
  }
  for n in drop {
    e.remove_const(n)
  }
}

///|
fn mark_prelude(e : @kernel.Env) -> Unit {
  for n, _ in e.consts {
    prelude_consts.val.add(n)
  }
}

///|
/// Theorems loaded without their proofs (see `stream_begin`): `#print axioms`
/// lists them apart from the axioms.
let unproved : Ref[Set[String]] = Ref(Set([]))

///|
/// The environments not in use, by name (see `select`), with their prelude
/// constants and unproved theorems.
let others : Map[String, (@kernel.Env, Set[String], Set[String])] = Map([])

///|
let current : Ref[String] = Ref("main")

///|
/// Makes the environment called name current, creating an empty one if
/// there is none, and returns its prelude size. Lesson 9 loads the
/// Riemann hypothesis' statement into its own environment, so that Mathlib's
/// names do not clash with those the other lessons declare.
pub fn select(name : String) -> Int32 {
  if name != current.val {
    others[current.val] = (env.val, prelude_consts.val, unproved.val)
    let (e, pc, u) = match others.get(name) {
      Some(x) => x
      None => (@kernel.Env::new(max_depth=depth_limit.val), Set([]), Set([]))
    }
    others.remove(name)
    env.val = e
    prelude_consts.val = pc
    unproved.val = u
    current.val = name
  }
  prelude_consts.val.length()
}

///|
priv struct Stream {
  parser : @export.Parser
  mut total : Int32
  mut added : Int32
  mut skipped : Int32
  mut failed : Int32
  last_decls : Array[String]
  errors : Array[Json]
  roots : Array[(Int32, String, String)] // (idx, name, error msg)
  unsupported : Array[(Int32, String, String)] // (idx, name, reason)
  cascades : Map[String, Int32]
  root_of : Map[String, String]
}

///|
let stream : Ref[Stream?] = Ref(None)

///|
fn stream_missing_const(name : String, msg : String) -> String? {
  let prefix = "\{name}: unknown constant "
  if msg.has_prefix(prefix) {
    Some(msg.clamped_view(start=prefix.length()).to_owned())
  } else {
    None
  }
}

///|
/// Starts checking an export and adding it to the prelude in chunks, like
/// `load_export` without holding the whole text. Feed it with `stream_feed`
/// and end with `stream_end`. The names in unproved are theorems that the
/// export gives as axioms, their proofs left out (see tutorial/rh/extract.py),
/// one per line; `#print axioms` lists them separately.
pub fn stream_begin(unproved_names : String) -> Unit {
  restore_prelude(env.val)
  for n in unproved_names.split("\n") {
    if n != "" {
      unproved.val.add(n.to_owned())
    }
  }
  let unsup : Array[(Int32, String, String)] = []
  let root_of : Map[String, String] = Map([])
  let parser = @export.Parser::new(on_unsupported=u => {
    for n in u.constants {
      root_of[n] = u.name
    }
    unsup.push((u.line, u.name, u.reason))
  })
  stream.val = Some({
    parser,
    total: 0,
    added: 0,
    skipped: 0,
    failed: 0,
    last_decls: [],
    errors: [],
    roots: [],
    unsupported: unsup,
    cascades: Map([]),
    root_of,
  })
}

///|
fn Stream::on_decl(self : Stream, d : @kernel.Decl) -> Unit {
  let i = self.total
  self.total += 1
  let e = env.val
  if d.constants().iter().all(n => e.get(n) is Some(_)) {
    self.skipped += 1
    return
  }
  e.add(d) catch {
    @kernel.KernelError(msg) => {
      self.errors.push(Json::string(msg))
      let root = stream_missing_const(d.name(), msg).bind(c => self.root_of.get(c))
      for n in d.constants() {
        self.root_of[n] = root.unwrap_or(d.name())
      }
      self.failed += 1
      match root {
        Some(r) => self.cascades[r] = self.cascades.get(r).unwrap_or(0) + 1
        None => self.roots.push((i, d.name(), msg))
      }
      return
    }
  }
  self.added += 1
  if !d.name().contains("._") && !d.name().contains(".match_") {
    self.last_decls.push(d.name())
    if self.last_decls.length() > 32 {
      self.last_decls.remove(0) |> ignore
    }
  }
}

///|
/// Feeds the next chunk of the export to `stream_begin`'s parser. Returns
/// `ok:<added>:<failed>` on success, or `err:<msg>` on a parse error.
pub fn stream_feed_stats(chunk : String) -> String {
  guard stream.val is Some(s) else { return "err:no stream_begin" }
  s.parser.feed(@utf8.encode(chunk), d => s.on_decl(d)) catch {
    @export.ExportError(msg) => return "err:\{msg}"
  }
  "ok:\{s.added}:\{s.failed}"
}

///|
/// Feeds the next chunk of the export to `stream_begin`'s parser. Returns ""
/// or a parse error.
pub fn stream_feed(chunk : String) -> String {
  guard stream.val is Some(s) else { return "no stream_begin" }
  s.parser.feed(@utf8.encode(chunk), d => s.on_decl(d)) catch {
    @export.ExportError(msg) => return msg
  }
  ""
}

///|
/// Ends the export, and returns `{"added": n, "skipped": n, "errors": [...], "rootCauses": [...], ...}`
/// or `{"error": msg}`.
pub fn stream_end() -> String {
  guard stream.val is Some(s) else {
    return ({ "error": "no stream_begin" } : Json).stringify()
  }
  stream.val = None
  s.parser.finish(d => s.on_decl(d)) catch {
    @export.ExportError(msg) => return ({ "error": msg } : Json).stringify()
  }
  mark_prelude(env.val)
  let root_causes : Array[Json] = s.roots.map(r => {
    let (_, name, msg) = r
    let casc = s.cascades.get(name).unwrap_or(0)
    ({ "name": name, "error": msg, "cascades": casc.to_double() } : Json)
  })
  let unsup_json : Array[Json] = s.unsupported.map(u => {
    let (_, name, reason) = u
    let casc = s.cascades.get(name).unwrap_or(0)
    ({ "name": name, "reason": reason, "cascades": casc.to_double() } : Json)
  })
  let cascades = s.failed - s.roots.length()
  (
    {
      "total": s.total.to_double(),
      "added": s.added.to_double(),
      "skipped": s.skipped.to_double(),
      "failed": s.failed.to_double(),
      "cascades": cascades.to_double(),
      "errors": s.errors,
      "rootCauses": Json::array(root_causes),
      "unsupported": Json::array(unsup_json),
      "recent": Json::array(s.last_decls.map(Json::string)),
    } : Json).stringify()
}

///|
/// Summarizes the current environment's constants by declaration kind, axioms,
/// and notable user theorems/definitions.
pub fn env_summary() -> String {
  let e = env.val
  let counts : Map[String, Int32] = Map([])
  let axioms : Array[String] = []
  let theorems : Array[String] = []
  let defs : Array[String] = []
  for name, c in e.consts {
    let k = kind_name(c)
    counts[k] = counts.get(k).unwrap_or(0) + 1
    match c.kind {
      Axiom =>
        if !unproved.val.contains(name) {
          axioms.push(name)
        }
      Thm(_) | ThmDropped =>
        if !name.contains("._") && !name.contains(".match_") {
          theorems.push(name)
        }
      Defn(_, _) =>
        if !name.contains("._") && !name.contains(".match_") && !name.has_prefix("inst") {
          defs.push(name)
        }
      _ => ()
    }
  }
  axioms.sort()
  theorems.sort()
  defs.sort()
  let kjson : Map[String, Json] = Map([])
  for k, cnt in counts {
    kjson[k] = Json::number(cnt.to_double())
  }
  (
    {
      "total": e.consts.length().to_double(),
      "unproved": unproved.val.length().to_double(),
      "kinds": Json::object(kjson),
      "axioms": Json::array(axioms[:@cmp.minimum(50, axioms.length())].iter().map(Json::string).collect()),
      "axiomCount": axioms.length().to_double(),
      "theorems": Json::array(theorems[:@cmp.minimum(80, theorems.length())].iter().map(Json::string).collect()),
      "theoremCount": theorems.length().to_double(),
      "defs": Json::array(defs[:@cmp.minimum(60, defs.length())].iter().map(Json::string).collect()),
    } : Json).stringify()
}

///|
/// Replaces the environment by an empty one with the given recursion limit.
pub fn reset(max_depth : Int32) -> Unit {
  env.val = @kernel.Env::new(max_depth~)
  depth_limit.val = max_depth
  prelude_consts.val = Set([])
  unproved.val = Set([])
}

///|
/// Checks the declarations of an NDJSON export and adds them to the prelude,
/// skipping those already there. Returns
/// `{"checked": n, "skipped": n, "errors": [...]}`.
pub fn load_export(text : String) -> String {
  let e = env.val
  restore_prelude(e)
  let decls = @export.parse(text) catch {
    @export.ExportError(msg) => return ({ "error": msg } : Json).stringify()
  }
  let mut checked = 0
  let mut skipped = 0
  let errors : Array[Json] = []
  for d in decls {
    if d.constants().iter().all(n => e.get(n) is Some(_)) {
      skipped += 1
      continue
    }
    e.add(d) catch {
      @kernel.KernelError(msg) => {
        errors.push(Json::string(msg))
        continue
      }
    }
    checked += 1
  }
  mark_prelude(e)
  ({ "checked": checked, "skipped": skipped, "errors": errors } : Json).stringify()
}

///|
/// The names of the constants containing q (case-insensitively), at most
/// limit of them, shortest first.
pub fn search(q : String, limit : Int32) -> String {
  let q = q.to_lower()
  let found = []
  for n, _ in env.val.consts {
    if n.to_lower().contains(q) && env.val.get(n) is Some(_) {
      found.push(n)
    }
  }
  found.sort_by((a, b) => {
    let c = a.length().compare(b.length())
    if c != 0 {
      c
    } else {
      a.compare(b)
    }
  })
  let r : Array[Json] = found[:@cmp.minimum(limit, found.length())]
    .iter()
    .map(n => Json::string(n))
    .collect()
  Json::array(r).stringify()
}

///|
/// Describes a constant: its kind, type and value (as `#print` does).
pub fn describe(name : String) -> String {
  print_const(name).stringify()
}

///|
priv suberror Rejected {
  Rejected(String)
}

///|
fn message(err : Error) -> String {
  match err {
    @kernel.KernelError(msg) | Rejected(msg) => msg
    e => e.to_string()
  }
}

///|
fn result(
  status : String,
  line : Int32,
  head : String,
  out : String,
  extra~ : Map[String, Json] = Map([]),
) -> Json {
  let m : Map[String, Json] = {
    "status": Json::string(status),
    "line": Json::number(line.to_double()),
    "head": Json::string(head),
    "out": Json::string(out),
  }
  for k, v in extra {
    m[k] = v
  }
  Json::object(m)
}

///|
fn kind_name(c : @kernel.ConstantInfo) -> String {
  match c.kind {
    Axiom => "axiom"
    Defn(_, _) => "def"
    Thm(_) | ThmDropped => "theorem"
    Opaque(_) => "opaque"
    Induct(_) => "inductive"
    Ctor(_) => "constructor"
    Rec(_) => "recursor"
    Quot(_) => "quotient"
  }
}

///|
/// The axioms that constant n transitively depends on, as `#print axioms`
/// reports them.
fn axioms_of(n : String) -> Array[String] {
  let seen : Set[String] = Set([])
  let axs = []
  let todo = [n]
  while todo.pop() is Some(m) {
    if seen.contains(m) {
      continue
    }
    seen.add(m)
    guard env.val.get(m) is Some(c) else { continue }
    if c.kind is Axiom {
      axs.push(m)
    }
    c.for_each_const(d => {
      if !seen.contains(d) {
        todo.push(d)
      }
    })
  }
  axs.sort()
  axs
}

///|
fn print_const(name : String) -> Json {
  guard env.val.get(name) is Some(c) else {
    return { "error": "unknown constant \{name}" }
  }
  let lps = if c.level_params.length() > 0 {
    ".{\{c.level_params.join(", ")}}"
  } else {
    ""
  }
  let lines = []
  lines.push("\{kind_name(c)} \{name}\{lps} : \{print_expr(c.ty)}")
  match c.kind {
    Defn(v, h) => {
      let hint = match h {
        Abbrev => "abbrev"
        OpaqueHint => "opaque"
        Regular(k) => "regular \{k}"
      }
      lines.push(":= \{print_expr(v, limit=20000)}")
      lines.push("-- reducibility hint: \{hint}")
    }
    Thm(v) | Opaque(v) => lines.push(":= \{print_expr(v, limit=20000)}")
    Induct(i) => {
      lines.push(
        "-- \{i.num_params} parameters, \{i.num_indices} indices; constructors: \{i.ctors.join(", ")}",
      )
      if i.all.length() > 1 {
        lines.push("-- mutual with: \{i.all.join(", ")}")
      }
      let flags = []
      if i.is_rec {
        flags.push("recursive")
      }
      if i.is_reflexive {
        flags.push("reflexive")
      }
      if i.num_nested > 0 {
        flags.push("\{i.num_nested} nested occurrence(s)")
      }
      if flags.length() > 0 {
        lines.push("-- " + flags.join(", "))
      }
    }
    Ctor(cv) =>
      lines.push(
        "-- constructor \{cv.idx} of \{cv.induct}: \{cv.num_params} parameters, \{cv.num_fields} fields",
      )
    Rec(r) => {
      lines.push(
        "-- \{r.num_params} params, \{r.num_motives} motive(s), \{r.num_minors} minor premise(s), \{r.num_indices} indices\{if r.k { ", K-like" } else { "" }}",
      )
      for rule in r.rules {
        lines.push(
          "-- ι rule for \{rule.ctor} (\{rule.num_fields} fields):\n   \{print_expr(rule.rhs, limit=4000)}",
        )
      }
    }
    Quot(k) =>
      lines.push(
        "-- built in: " +
        (match k {
          QuotType => "the quotient type former"
          QuotMk => "the constructor"
          QuotLift => "the eliminator (reduces on Quot.mk)"
          QuotInd => "the induction principle"
        }),
      )
    Axiom | ThmDropped => ()
  }
  { "name": name, "kind": kind_name(c), "text": lines.join("\n") }
}

///|
fn expr_dag_stats(root : @kernel.Expr) -> (Int32, @bigint.BigInt, Map[String, Int32]) {
  let memo : Map[Int64, @bigint.BigInt] = Map([])
  let kinds : Map[String, Int32] = Map([])
  let bump = (k : String) => kinds[k] = kinds.get(k).unwrap_or(0) + 1
  let one = @bigint.BigInt::from_int(1)
  fn go(e : @kernel.Expr) -> @bigint.BigInt {
    if memo.get(e.id) is Some(t) {
      return t
    }
    let t = match e.node {
      BVar(_) => {
        bump("bvar")
        one
      }
      FVar(_, _, _) => {
        bump("fvar")
        one
      }
      Sort(_) => {
        bump("sort")
        one
      }
      Const(_, _) => {
        bump("const")
        one
      }
      NatLit(_) | StrLit(_) => {
        bump("lit")
        one
      }
      App(f, a) => {
        bump("app")
        one + go(f) + go(a)
      }
      Lam(ty~, body~, ..) => {
        bump("lam")
        one + go(ty) + go(body)
      }
      Pi(ty~, body~, ..) => {
        bump("forallE")
        one + go(ty) + go(body)
      }
      Let(_, ty, val, body) => {
        bump("letE")
        one + go(ty) + go(val) + go(body)
      }
      Proj(_, _, s) => {
        bump("proj")
        one + go(s)
      }
    }
    memo[e.id] = t
    t
  }

  let tree = go(root)
  (memo.length(), tree, kinds)
}

///|
fn const_anatomy(name : String) -> (String, Json)? {
  guard env.val.get(name) is Some(c) else { return None }
  let (ty_dag, ty_tree, _) = expr_dag_stats(c.ty)
  let val_expr : @kernel.Expr? = match c.kind {
    Defn(v, _) | Thm(v) | Opaque(v) => Some(v)
    _ => None
  }
  let (val_dag, val_tree, kinds) = match val_expr {
    Some(v) => expr_dag_stats(v)
    None => {
      let (_, _, ks) = expr_dag_stats(c.ty)
      (0, @bigint.BigInt::from_int(0), ks)
    }
  }
  let direct : Set[String] = Set([])
  match val_expr {
    Some(v) => {
      let seen : Map[Int64, Bool] = Map([])
      fn collect(e : @kernel.Expr) -> Unit {
        if seen.contains(e.id) {
          return
        }
        seen[e.id] = true
        match e.node {
          Const(n, _) => if n != name { direct.add(n) }
          App(f, a) => {
            collect(f)
            collect(a)
          }
          Lam(ty~, body~, ..) | Pi(ty~, body~, ..) => {
            collect(ty)
            collect(body)
          }
          Let(_, t, v2, b) => {
            collect(t)
            collect(v2)
            collect(b)
          }
          Proj(_, _, s) => collect(s)
          _ => ()
        }
      }

      collect(v)
    }
    None => c.for_each_const(d => if d != name { direct.add(d) })
  }
  let pfx = name + "."
  let aux = []
  let proved_deps = []
  let trusted_deps = []
  let axioms = []
  let defs = []
  for d in direct {
    if d.has_prefix(pfx) {
      aux.push(d)
      continue
    }
    match env.val.get(d) {
      Some({ kind: Thm(_), .. }) => proved_deps.push(d)
      Some({ kind: Axiom, .. }) =>
        if unproved.val.contains(d) {
          trusted_deps.push(d)
        } else {
          axioms.push(d)
        }
      Some({ kind: Defn(_, _), .. }) => defs.push(d)
      _ => ()
    }
  }
  aux.sort()
  proved_deps.sort()
  trusted_deps.sort()
  axioms.sort()
  defs.sort()

  // Also include theorems referenced inside auxiliary `_proof_` / `_simp_` helpers!
  let sub_proved : Set[String] = Set([])
  let sub_trusted : Set[String] = Set([])
  for a in aux {
    if env.val.get(a) is Some(ac) {
      ac.for_each_const(d => {
        if d != name && !d.has_prefix(pfx) {
          match env.val.get(d) {
            Some({ kind: Thm(_), .. }) if !proved_deps.contains(d) =>
              sub_proved.add(d)
            Some({ kind: Axiom, .. }) if unproved.val.contains(d) &&
              !trusted_deps.contains(d) => sub_trusted.add(d)
            _ => ()
          }
        }
      })
    }
  }
  for d in sub_proved {
    proved_deps.push(d)
  }
  for d in sub_trusted {
    trusted_deps.push(d)
  }
  proved_deps.sort()
  let is_plumbing = (s : String) =>
    s.has_prefix("Eq.") ||
    s.has_prefix("Iff.") ||
    s.has_prefix("And.") ||
    s.has_prefix("Or.") ||
    s.has_prefix("Lean.") ||
    s.has_prefix("Mathlib.Tactic.") ||
    s.has_prefix("Classical.") ||
    s.has_prefix("inst") ||
    s.contains(".inst") ||
    s.contains(".toIs") ||
    s.contains(".toAdd") ||
    s.contains(".toMul") ||
    s.contains("._") ||
    s == "congr" ||
    s == "congrArg" ||
    s == "congrFun" ||
    s == "funext" ||
    s == "propext" ||
    s == "eq_self" ||
    s == "eq_true" ||
    s == "eq_false" ||
    s == "of_eq_true" ||
    s == "of_eq_false" ||
    s == "id"
  trusted_deps.sort_by((a, b) => {
    let rank = (s : String) =>
      if is_plumbing(s) {
        2
      } else if s.contains("zeta") ||
        s.contains("Zeta") ||
        s.contains("LFunction") ||
        s.contains("entireL") ||
        s.contains("Gamma") ||
        s.contains("prime") ||
        s.contains("Prime") ||
        s.contains("heegner") ||
        s.contains("Heegner") ||
        s.contains("covolume") ||
        s.contains("integral_forms") ||
        s.contains("PolarWindow") ||
        s.has_prefix("Data.") ||
        s.has_prefix("Parameters.") ||
        s.has_prefix("Dirichlet") {
        0
      } else {
        1
      }
    let ra = rank(a)
    let rb = rank(b)
    if ra != rb {
      ra.compare(rb)
    } else {
      a.compare(b)
    }
  })

  let kjson : Map[String, Json] = Map([])
  for k, cnt in kinds {
    kjson[k] = Json::number(cnt.to_double())
  }
  let tree_str = if val_dag > 0 { val_tree.to_string() } else { ty_tree.to_string() }
  let tree_short = if tree_str.length() > 12 {
    "~10^\{tree_str.length() - 1} (\{tree_str.length()}-digit tree without hash-consing)"
  } else {
    tree_str
  }
  let lines = []
  lines.push("\{kind_name(c)} \{name}")
  lines.push("  statement : \{print_expr(c.ty, limit=400)}")
  if val_dag > 0 {
    lines.push(
      "  DAG size  : \{val_dag} unique kernel Expr nodes (statement: \{ty_dag}) · unshared tree: \{tree_short}",
    )
  } else {
    lines.push("  DAG size  : \{ty_dag} unique kernel Expr nodes in statement · unshared tree: \{tree_short}")
  }
  if aux.length() > 0 {
    lines.push("  aux decls : \{aux.length()} (\{aux[:@cmp.minimum(6, aux.length())].join(", ")}\{if aux.length() > 6 { ", …" } else { "" }})")
  }
  if proved_deps.length() > 0 {
    lines.push("  calls proved theorems (\{proved_deps.length()}): \{proved_deps[:@cmp.minimum(8, proved_deps.length())].join(", ")}\{if proved_deps.length() > 8 { ", …" } else { "" }}")
  }
  if trusted_deps.length() > 0 {
    lines.push("  calls external lemmas (\{trusted_deps.length()}): \{trusted_deps[:@cmp.minimum(8, trusted_deps.length())].join(", ")}\{if trusted_deps.length() > 8 { ", …" } else { "" }}")
  }
  let aj : Json = {
    "name": name,
    "kind": kind_name(c),
    "type": print_expr(c.ty, limit=600),
    "typeDag": ty_dag.to_double(),
    "valueDag": val_dag.to_double(),
    "treeNodes": tree_str,
    "kinds": Json::object(kjson),
    "aux": Json::array(aux.map(Json::string)),
    "provedDeps": Json::array(proved_deps.map(Json::string)),
    "trustedDeps": Json::array(trusted_deps.map(Json::string)),
    "axioms": Json::array(axioms.map(Json::string)),
    "defs": Json::array(defs[:@cmp.minimum(24, defs.length())].iter().map(Json::string).collect()),
  }
  Some((lines.join("\n"), aj))
}

///|
/// A Regular hint's height: one more than the highest definition used.
fn height(v : @kernel.Expr) -> Int32 {
  let seen : Map[Int64, Bool] = Map([])
  let mut h = 0
  fn go(e : @kernel.Expr) -> Unit {
    if seen.contains(e.id) {
      return
    }
    seen[e.id] = true
    match e.node {
      Const(n, _) =>
        if env.val.get(n) is Some({ kind: Defn(_, Regular(k)), .. }) && k > h {
          h = k
        }
      App(f, a) => {
        go(f)
        go(a)
      }
      Lam(ty~, body~, ..) | Pi(ty~, body~, ..) => {
        go(ty)
        go(body)
      }
      Let(_, t, x, b) => {
        go(t)
        go(x)
        go(b)
      }
      Proj(_, _, x) => go(x)
      _ => ()
    }
  }

  go(v)
  h + 1
}

///|
fn count_pis(e : @kernel.Expr) -> Int32 {
  let mut n = 0
  let mut t = e
  while t.node is Pi(body~, ..) {
    n += 1
    t = body
  }
  n
}

///|
/// Runs a command; raises KernelError if the kernel rejects it.
fn exec(p : Parser, cmd : Command, line : Int32, head : String) -> Json raise {
  let e = env.val
  let lps = p.universes
  let show = (x : @kernel.Expr) => print_expr(x)
  match cmd {
    Universe(us) => result("ok", line, head, "universe \{us.join(" ")}")
    Decl(kind, n, ls, ty, value) => {
      let c : @kernel.ConstantInfo = {
        name: n,
        level_params: ls,
        ty,
        kind: match (kind, value) {
          ("axiom", _) | (_, None) => Axiom
          ("theorem", Some(v)) => Thm(v)
          ("opaque", Some(v)) => Opaque(v)
          ("abbrev", Some(v)) => Defn(v, Abbrev)
          (_, Some(v)) => Defn(v, Regular(height(v)))
        },
      }
      e.add(Single(c))
      result("ok", line, head, "✓ \{kind} \{n} accepted by the kernel", extra={
        "decl": print_const(n),
      })
    }
    Inductive(ls, np, types, ctors) => {
      let all = types.map(t => t.0)
      let tinfos = []
      let cinfos = []
      for k, t in types {
        let (tn, tty) = t
        tinfos.push(
          (
            {
              name: tn,
              level_params: ls,
              ty: tty,
              kind: Induct({
                num_params: np,
                num_indices: count_pis(tty) - np,
                all,
                ctors: ctors[k].map(c => c.0),
                num_nested: 0,
                is_rec: false,
                is_reflexive: false,
              }),
            } : @kernel.ConstantInfo),
        )
        for i, c in ctors[k] {
          cinfos.push(
            (
              {
                name: c.0,
                level_params: ls,
                ty: c.1,
                kind: Ctor({
                  induct: tn,
                  idx: i,
                  num_params: np,
                  num_fields: count_pis(c.1) - np,
                }),
              } : @kernel.ConstantInfo),
          )
        }
      }
      let added = e.add_inductive_generated(tinfos, cinfos)
      // Show the types first, then constructors, then recursors.
      let order = (n : String) => {
        match e.get(n) {
          Some({ kind: Induct(_), .. }) => 0
          Some({ kind: Ctor(_), .. }) => 1
          _ => 2
        }
      }
      added.sort_by((a, b) => {
        let c = order(a).compare(order(b))
        if c != 0 {
          c
        } else {
          a.compare(b)
        }
      })
      let decls : Array[Json] = added.map(print_const)
      result(
        "ok",
        line,
        head,
        "✓ inductive \{all.join(", ")} accepted; the kernel generated: \{added.join(", ")}",
        extra={ "decls": Json::array(decls) },
      )
    }
    Check(x) => {
      let t = tidy_sorts(e.infer_expr(lps, x))
      result("ok", line, head, "\{show(x)}\n  : \{show(t)}")
    }
    Whnf(x) => result("ok", line, head, show(e.whnf_expr(lps, x)))
    WhnfCore(x) => result("ok", line, head, show(e.whnf_core_expr(lps, x)))
    Steps(x) => {
      e.infer_expr(lps, x) |> ignore
      let st = { env: e, lps, }
      let steps = st.trace(x, 80)
      let js : Array[Json] = [
        { "rule": "start", "term": print_expr(x, limit=1500) },
      ]
      for s in steps {
        js.push({ "rule": s.0, "term": print_expr(s.1, limit=1500) })
      }
      let last = if steps.length() > 0 {
        steps[steps.length() - 1].1
      } else {
        x
      }
      result(
        "ok",
        line,
        head,
        "\{steps.length()} step(s) to weak head normal form: \{print_expr(last, limit=300)}",
        extra={ "steps": Json::array(js) },
      )
    }
    Defeq(a, b) => {
      e.infer_expr(lps, a) |> ignore
      e.infer_expr(lps, b) |> ignore
      if e.is_def_eq_expr(lps, a, b) {
        result("ok", line, head, "✓ definitionally equal")
      } else {
        result("info", line, head, "✗ not definitionally equal")
      }
    }
    Print(n) => {
      let j = print_const(n)
      match j {
        { "text": String(t), .. } => result("ok", line, head, t)
        _ => raise Rejected("unknown constant \{n}")
      }
    }
    PrintAxioms(n) => {
      guard env.val.get(n) is Some(_) else {
        raise Rejected("unknown constant \{n}")
      }
      let all = axioms_of(n)
      let axs = all.filter(a => !unproved.val.contains(a))
      let thms = all.filter(a => unproved.val.contains(a))
      let mut out = if axs.is_empty() {
        "'\{n}' does not depend on any axioms"
      } else {
        "'\{n}' depends on axioms: [\{axs.join(", ")}]"
      }
      if !thms.is_empty() {
        out += "\nand on \{thms.length()} theorems whose proofs were left out of this export"
      }
      result("ok", line, head, out)
    }
    Tree(x) =>
      result("ok", line, head, print_expr(x, raw=true), extra={
        "tree": expr_tree(x),
      })
    Anatomy(n) =>
      match const_anatomy(n) {
        Some((txt, aj)) =>
          result("ok", line, head, txt, extra={ "anatomy": aj })
        None => raise Rejected("unknown constant \{n}")
      }
    Guard(x, t) => {
      let xt = e.infer_expr(lps, x)
      e.infer_expr(lps, t) |> ignore
      if e.is_def_eq_expr(lps, xt, t) {
        result("ok", line, head, "✓ \{show(x)} : \{show(t)}")
      } else {
        raise Rejected("\{show(x)} has type\n  \{show(xt)}\nnot\n  \{show(t)}")
      }
    }
    GuardDefeq(a, b, want) => {
      e.infer_expr(lps, a) |> ignore
      e.infer_expr(lps, b) |> ignore
      let r = e.is_def_eq_expr(lps, a, b)
      if r == want {
        result(
          "ok",
          line,
          head,
          if want {
            "✓ definitionally equal"
          } else {
            "✓ not definitionally equal"
          },
        )
      } else {
        raise Rejected(
          if want {
            "expected these to be definitionally equal:\n  \{show(a)}\n  \{show(b)}"
          } else {
            "expected these not to be definitionally equal"
          },
        )
      }
    }
    LevelCmp(a, op, b) => {
      let r = if op == "≤" {
        @kernel.level_leq(a, b)
      } else {
        @kernel.level_equiv(a, b)
      }
      result(
        if r {
          "ok"
        } else {
          "info"
        },
        line,
        head,
        "\{if r { "✓" } else { "✗" }} \{print_level(a)} \{op} \{print_level(b)} \{if r { "holds" } else { "does not hold" }} for every assignment of the universe parameters",
      )
    }
    Fails(inner) => {
      let r = exec(p, inner, line, head) catch {
        err =>
          return result(
            "ok",
            line,
            head,
            "✓ rejected, as expected:\n\{message(err)}",
          )
      }
      if r is { "status": "info", "out": String(o), .. } {
        return result("ok", line, head, "✓ fails, as expected:\n\{o}")
      }
      raise Rejected("expected the kernel to reject this, but it was accepted")
    }
  }
}

///|
/// Checks a program on top of the prelude. Returns a JSON array of results,
/// one per command: `{"status": "ok"|"info"|"error", "line", "head", "out",
/// ...}`.
pub fn run(src : String) -> String {
  let e = env.val
  restore_prelude(e)
  let results : Array[Json] = []
  let lines = src.split("\n").map(l => l.to_owned()).collect()
  let head_of = (line : Int32) => {
    let l = if line >= 1 && line <= lines.length() {
      lines[line - 1].trim().to_owned()
    } else {
      ""
    }
    if l.length() > 80 {
      l.clamped_view(start=0, end=77).to_owned() + "…"
    } else {
      l
    }
  }
  let p = Parser::new(src, e) catch {
    SyntaxError(msg, line, col) => {
      results.push(
        result(
          "error",
          line,
          head_of(line),
          "syntax error (\{line}:\{col}): \{msg}",
        ),
      )
      return Json::array(results).stringify()
    }
  }
  while true {
    let line = p.toks[p.pos].line
    let cmd = p.command() catch {
      SyntaxError(msg, l, col) => {
        results.push(
          result("error", l, head_of(l), "syntax error (\{l}:\{col}): \{msg}"),
        )
        p.scope.clear()
        p.pending.clear()
        p.recover()
        continue
      }
    }
    guard cmd is Some(cmd) else { break }
    let r = exec(p, cmd, line, head_of(line)) catch {
      err => result("error", line, head_of(line), message(err))
    }
    results.push(r)
  }
  Json::array(results).stringify()
}

///|
/// Simplifies the universe levels of the sorts in e (infer returns e.g.
/// `Sort (imax 2 1)` for a function type; it is displayed as `Type 1`).
fn tidy_sorts(e : @kernel.Expr) -> @kernel.Expr {
  if e.node is Sort(l) {
    return @kernel.sort(tidy_level(l))
  }
  match e.node {
    App(f, a) => @kernel.app(tidy_sorts(f), tidy_sorts(a))
    Lam(name~, ty~, body~, info~) =>
      @kernel.lam(name, tidy_sorts(ty), tidy_sorts(body), info)
    Pi(name~, ty~, body~, info~) =>
      @kernel.pi(name, tidy_sorts(ty), tidy_sorts(body), info)
    Let(n, t, v, b) =>
      @kernel.let_in(n, tidy_sorts(t), tidy_sorts(v), tidy_sorts(b))
    Proj(s, i, x) => @kernel.proj(s, i, tidy_sorts(x))
    _ => e
  }
}

///|
/// A display normal form for levels: the kernel's simplification, then
/// flattening `max` and dropping terms another term already dominates
/// (`max 2 (max 1 1)` ↦ `2`, `max (u+1) 1` ↦ `u+1`).
fn tidy_level(l : @kernel.Level) -> @kernel.Level {
  let terms : Array[(@kernel.Level, Int32)] = []
  fn collect(l : @kernel.Level) {
    match l {
      Max(a, b) => {
        collect(a)
        collect(b)
      }
      _ => {
        let mut base = l
        let mut k = 0
        while base is Succ(x) {
          base = x
          k += 1
        }
        let base = match base {
          IMax(a, b) => @kernel.Level::IMax(tidy_level(a), tidy_level(b))
          b => b
        }
        match terms.search_by(t => t.0 == base) {
          Some(i) => if terms[i].1 < k { terms[i] = (base, k) }
          None => terms.push((base, k))
        }
      }
    }
  }
  collect(@kernel.level_simplify(l))
  let others = terms.filter(t => !(t.0 is Zero))
  let kept = match terms.search_by(t => t.0 is Zero) {
    Some(i) if others.iter().all(t => t.1 < terms[i].1) => others + [terms[i]]
    _ => if others.is_empty() { terms } else { others }
  }
  let out = kept.map(t => {
    let mut r = t.0
    for _ in 0..<t.1 {
      r = Succ(r)
    }
    r
  })
  let mut r = out[out.length() - 1]
  for i = out.length() - 2; i >= 0; i = i - 1 {
    r = Max(out[i], r)
  }
  r
}
