///|
#derive(Eq, Hash)
pub(all) enum BinderInfo {
  Default
  Implicit
  StrictImplicit
  InstImplicit
}

///|
/// A Lean expression. Bound variables are de Bruijn indices; while type
/// checking, binders are opened by replacing them with free variables (FVar)
/// that carry their type ("locally nameless").
///
/// Every Expr except FVar is hash-consed (see `mk`): structurally equal terms
/// are the same node, so `==` (which compares ids) is structural equality and
/// the type checker's caches hit for any equal term. Binder names and binder
/// info are not part of the identity, so alpha-equivalent terms share a node.
pub struct Expr {
  id : Int64 // unique; Int64 so that long runs cannot wrap it around
  hash : Int32 // of the node, for the intern table
  node : Node
  bvar_range : Int32 // 1 + largest loose bound variable index (0 = closed)
  has_fvar : Bool
  has_lparam : Bool
}

///|
pub(all) enum Node {
  BVar(Int32)
  FVar(String, Expr, BinderInfo) // an opened binder: name, type; unique by id
  Sort(Level)
  Const(String, Array[Level])
  App(Expr, Expr)
  Lam(name~ : String, ty~ : Expr, body~ : Expr, info~ : BinderInfo) // fun (name : type) => body
  Pi(name~ : String, ty~ : Expr, body~ : Expr, info~ : BinderInfo) // (name : type) → body
  Let(String, Expr, Expr, Expr) // let name : type := value; body
  NatLit(@bigint.BigInt)
  StrLit(String)
  Proj(String, Int32, Expr) // field idx (0-based) of a value of structure name
}

///|
pub impl Eq for Expr with fn equal(a, b) {
  a.id == b.id
}

///|
pub impl Hash for Expr with fn hash_combine(self, h) {
  h.combine_int64(self.id)
}

///|
let next_id : Ref[Int64] = Ref(0L)

///|
/// Node identity for hash-consing: children by id, binder names and info ignored.
impl Eq for Node with fn equal(a, b) {
  match (a, b) {
    (BVar(i), BVar(j)) => i == j
    (FVar(_), FVar(_)) => physical_equal(a, b)
    (Sort(l), Sort(m)) => l == m
    (Const(n, ls), Const(m, ms)) => n == m && ls == ms
    (App(f, x), App(g, y)) => f == g && x == y
    (Lam(ty=t, body=b, ..), Lam(ty=u, body=c, ..))
    | (Pi(ty=t, body=b, ..), Pi(ty=u, body=c, ..)) => t == u && b == c
    (Let(_, t, v, b), Let(_, u, w, c)) => t == u && v == w && b == c
    (NatLit(n), NatLit(m)) => n == m
    (StrLit(s), StrLit(t)) => s == t
    (Proj(n, i, s), Proj(m, j, t)) => n == m && i == j && s == t
    _ => false
  }
}

///|
fn mix(h : Int32, x : Int32) -> Int32 {
  let h = (h ^ x) * -1640531535 // 0x9E3779B1
  h ^ (h >> 15)
}

///|
/// The hash of a node, consistent with its Eq: children by id.
fn node_hash(node : Node) -> Int32 {
  match node {
    BVar(i) => mix(1, i)
    FVar(_, _, _) => 0 // never interned
    Sort(l) => mix(3, Hash::hash(l))
    Const(n, ls) => {
      let mut h = mix(4, Hash::hash(n))
      for l in ls {
        h = mix(h, Hash::hash(l))
      }
      h
    }
    App(f, a) => app_hash(f, a)
    Lam(ty=t, body=b, ..) => mix(mix(6, t.id_hash()), b.id_hash())
    Pi(ty=t, body=b, ..) => mix(mix(7, t.id_hash()), b.id_hash())
    Let(_, t, v, b) => mix(mix(mix(8, t.id_hash()), v.id_hash()), b.id_hash())
    NatLit(n) => mix(9, Hash::hash(n))
    StrLit(s) => mix(10, Hash::hash(s))
    Proj(n, i, s) => mix(mix(mix(11, Hash::hash(n)), i), s.id_hash())
  }
}

///|
fn app_hash(f : Expr, a : Expr) -> Int32 {
  mix(mix(5, f.id_hash()), a.id_hash())
}

///|
fn Expr::id_hash(self : Expr) -> Int32 {
  self.id.to_int() ^ (self.id >> 32).to_int()
}

///|
/// An open-addressing (linear probing) set of interned nodes. The hashes are
/// kept inline so that probing does not touch the nodes.
priv struct InternTable {
  mut hashes : FixedArray[Int32]
  mut slots : FixedArray[Expr?]
  mut size : Int32
}

///|
fn InternTable::new(capacity : Int32) -> InternTable {
  {
    hashes: FixedArray::make(capacity, 0),
    slots: FixedArray::make(capacity, None),
    size: 0,
  }
}

///|
fn InternTable::find(self : InternTable, node : Node, h : Int32) -> Expr? {
  let mask = self.slots.length() - 1
  let mut i = h & mask
  while self.slots[i] is Some(e) {
    if self.hashes[i] == h && e.node == node {
      return Some(e)
    }
    i = (i + 1) & mask
  }
  None
}

///|
/// `find(App(f, a))` without allocating the node.
fn InternTable::find_app(
  self : InternTable,
  f : Expr,
  a : Expr,
  h : Int32,
) -> Expr? {
  let mask = self.slots.length() - 1
  let mut i = h & mask
  while self.slots[i] is Some(e) {
    if self.hashes[i] == h && e.node is App(g, b) && g == f && b == a {
      return Some(e)
    }
    i = (i + 1) & mask
  }
  None
}

///|
fn InternTable::insert(self : InternTable, e : Expr) -> Unit {
  if (self.size + 1) * 4 > self.slots.length() * 3 {
    let old = self.slots
    self.hashes = FixedArray::make(old.length() * 2, 0)
    self.slots = FixedArray::make(old.length() * 2, None)
    for x in old {
      if x is Some(x) {
        self.place(x)
      }
    }
  }
  self.place(e)
  self.size += 1
}

///|
fn InternTable::place(self : InternTable, e : Expr) -> Unit {
  let mask = self.slots.length() - 1
  let mut i = e.hash & mask
  while self.slots[i] is Some(_) {
    i = (i + 1) & mask
  }
  self.hashes[i] = e.hash
  self.slots[i] = Some(e)
}

///|
/// Interned nodes live in two generations. While a declaration is checked
/// (see `Env::add`), new nodes go to the scratch table; afterwards the nodes
/// reachable from the constants the declaration added are promoted to the
/// permanent table and the rest are dropped. No live term refers to a dropped
/// node then, so every structure still has a single node.
let interned : InternTable = InternTable::new(1 << 16)

///|
let scratch_capacity : Int32 = 1024

///|
let scratch : Ref[InternTable] = Ref(InternTable::new(scratch_capacity))

///|
let scratch_active : Ref[Bool] = Ref(false)

///|
/// Nodes with a larger id were created in the current scratch generation
/// (none when there is no scratch generation).
let scratch_base : Ref[Int64] = Ref(9223372036854775807L)

///|
fn new_expr(node : Node, hash : Int32) -> Expr {
  fn max(a : Int32, b : Int32) {
    if a > b {
      a
    } else {
      b
    }
  }

  let mut bvar_range = 0
  let mut has_fvar = false
  let mut has_lparam = false
  match node {
    BVar(i) => bvar_range = i + 1
    FVar(_, _, _) => has_fvar = true
    Sort(l) => has_lparam = l.has_param()
    Const(_, ls) => has_lparam = ls.iter().any(Level::has_param)
    NatLit(_) | StrLit(_) => ()
    App(f, a) => {
      bvar_range = max(f.bvar_range, a.bvar_range)
      has_fvar = f.has_fvar || a.has_fvar
      has_lparam = f.has_lparam || a.has_lparam
    }
    Lam(ty=t, body=b, ..) | Pi(ty=t, body=b, ..) => {
      bvar_range = max(t.bvar_range, b.bvar_range - 1)
      has_fvar = t.has_fvar || b.has_fvar
      has_lparam = t.has_lparam || b.has_lparam
    }
    Let(_, t, v, b) => {
      bvar_range = max(max(t.bvar_range, v.bvar_range), b.bvar_range - 1)
      has_fvar = t.has_fvar || v.has_fvar || b.has_fvar
      has_lparam = t.has_lparam || v.has_lparam || b.has_lparam
    }
    Proj(_, _, s) => {
      bvar_range = s.bvar_range
      has_fvar = s.has_fvar
      has_lparam = s.has_lparam
    }
  }
  next_id.val += 1
  { id: next_id.val, hash, node, bvar_range, has_fvar, has_lparam, }
}

///|
fn intern(e : Expr) -> Expr {
  if scratch_active.val {
    scratch.val.insert(e)
  } else {
    interned.insert(e)
  }
  e
}

///|
/// Returns the unique node for `node` (hash-consing).
fn mk(node : Node) -> Expr {
  let h = node_hash(node)
  let base = scratch_base.val
  let may_be_permanent = match node {
    App(a, b) | Lam(ty=a, body=b, ..) | Pi(ty=a, body=b, ..) =>
      a.id <= base && b.id <= base
    Let(_, t, v, b) => t.id <= base && v.id <= base && b.id <= base
    Proj(_, _, a) => a.id <= base
    _ => true
  }
  if may_be_permanent && interned.find(node, h) is Some(e) {
    return e
  }
  if scratch_active.val && scratch.val.find(node, h) is Some(e) {
    return e
  }
  intern(new_expr(node, h))
}

///|
/// How many `begin_scratch` calls have not been ended yet.
let scratch_depth : Ref[Int32] = Ref(0)

///|
/// Roots passed to nested `end_scratch` calls, promoted by the outermost one.
let scratch_roots : Array[Expr] = []

///|
/// Starts a scratch generation of interned nodes. Calls may be nested: the
/// generation ends with the outermost `end_scratch`. The export parser starts
/// one before it builds a declaration's terms, so that only the terms
/// `Env::add` keeps outlive it.
pub fn begin_scratch() -> Unit {
  scratch_depth.val += 1
  if scratch_depth.val == 1 {
    scratch_active.val = true
    scratch_base.val = next_id.val
  }
}

///|
/// Ends the scratch generation: the nodes reachable from roots (and from the
/// roots of nested calls) are kept, the other scratch nodes are dropped.
pub fn end_scratch(roots : Array[Expr]) -> Unit {
  scratch_roots.append(roots)
  scratch_depth.val -= 1
  if scratch_depth.val > 0 {
    return
  }
  let base = scratch_base.val
  fn promote(e : Expr) -> Unit {
    if e.id <= base ||
      e.node is FVar(_, _, _) ||
      interned.find(e.node, e.hash) is Some(_) {
      return
    }
    match e.node {
      App(f, a) => {
        promote(f)
        promote(a)
      }
      Lam(ty=t, body=b, ..) | Pi(ty=t, body=b, ..) => {
        promote(t)
        promote(b)
      }
      Let(_, t, v, b) => {
        promote(t)
        promote(v)
        promote(b)
      }
      Proj(_, _, s) => promote(s)
      _ => ()
    }
    interned.insert(e)
  }

  for r in scratch_roots {
    promote(r)
  }
  scratch_roots.clear()
  scratch_active.val = false
  scratch_base.val = 9223372036854775807L
  scratch.val = InternTable::new(scratch_capacity)
}

///|
/// Whether e is in the permanent generation: outside a scratch generation,
/// whether it is still the unique node for its structure.
pub fn is_permanent(e : Expr) -> Bool {
  e.id <= scratch_base.val &&
  !(e.node is FVar(_, _, _)) &&
  interned.find(e.node, e.hash) is Some(x) &&
  physical_equal(x, e)
}

///|
pub fn bvar(i : Int32) -> Expr {
  mk(BVar(i))
}

///|
pub fn sort(l : Level) -> Expr {
  mk(Sort(l))
}

///|
pub fn cnst(n : String, ls : Array[Level]) -> Expr {
  mk(Const(n, ls))
}

///|
pub fn app(f : Expr, a : Expr) -> Expr {
  let h = app_hash(f, a)
  // Permanent nodes only have permanent children.
  if f.id <= scratch_base.val &&
    a.id <= scratch_base.val &&
    interned.find_app(f, a, h) is Some(e) {
    return e
  }
  if scratch_active.val && scratch.val.find_app(f, a, h) is Some(e) {
    return e
  }
  intern(new_expr(App(f, a), h))
}

///|
pub fn lam(name : String, ty : Expr, body : Expr, info : BinderInfo) -> Expr {
  mk(Lam(name~, ty~, body~, info~))
}

///|
pub fn pi(name : String, ty : Expr, body : Expr, info : BinderInfo) -> Expr {
  mk(Pi(name~, ty~, body~, info~))
}

///|
pub fn let_in(n : String, ty : Expr, val : Expr, body : Expr) -> Expr {
  mk(Let(n, ty, val, body))
}

///|
pub fn nat(v : @bigint.BigInt) -> Expr {
  mk(NatLit(v))
}

///|
pub fn str(s : String) -> Expr {
  mk(StrLit(s))
}

///|
pub fn proj(s : String, idx : Int32, e : Expr) -> Expr {
  mk(Proj(s, idx, e))
}

///|
/// A fresh free variable. Not hash-consed: every call makes a new one.
fn fvar(n : String, ty : Expr, bi : BinderInfo) -> Expr {
  new_expr(FVar(n, ty, bi), 0)
}

///|
fn mk_apps(f : Expr, args : ArrayView[Expr]) -> Expr {
  args.fold(init=f, app)
}

///|
/// Splits `f a1 ... an` into f and [a1, ..., an].
fn Expr::app_args(self : Expr) -> (Expr, Array[Expr]) {
  let args = []
  let mut e = self
  while e.node is App(f, a) {
    args.push(a)
    e = f
  }
  args.rev_in_place()
  (e, args)
}

///|
/// The head of `f a1 ... an`, f.
fn Expr::head(self : Expr) -> Expr {
  let mut e = self
  while e.node is App(f, _) {
    e = f
  }
  e
}

///|
/// Applies the lambda f to args: as many arguments as there are leading
/// lambdas are substituted at once, and the rest are reapplied.
fn beta(f : Expr, args : ArrayView[Expr]) -> Expr {
  let mut f = f
  let mut i = 0
  while i < args.length() && f.node is Lam(body~, ..) {
    f = body
    i += 1
  }
  mk_apps(instantiate_rev(f, args[:i]), args[i:])
}

///|
/// Rebuilds a Lam or Pi with a new type and body (keeping it if unchanged).
fn Expr::with_binder(self : Expr, ty : Expr, body : Expr) -> Expr {
  match self.node {
    Lam(ty=t, body=b, ..) | Pi(ty=t, body=b, ..) if t == ty && b == body => self
    Lam(name=n, info=bi, ..) => lam(n, ty, body, bi)
    Pi(name=n, info=bi, ..) => pi(n, ty, body, bi)
    _ => abort("with_binder: not a binder")
  }
}

///|
/// A map from (node id, depth) to the result of `rewrite`. Caches are reused
/// across calls (rewrites can nest, hence a pool) so a rewrite of a small
/// term does not allocate a table.
priv struct RewriteCache {
  mut keys : FixedArray[Int64] // -1 for empty slots
  mut vals : FixedArray[Expr?]
  used : Array[Int32] // occupied slots, for clearing
}

///|
let rewrite_pool : Array[RewriteCache] = []

///|
let rewrite_cache_max : Int32 = 1 << 16

///|
/// Binder depths stay far below 2^24 (recursion is bounded, see
/// TypeChecker::enter), so the key is unique.
fn rewrite_key(e : Expr, depth : Int32) -> Int64 {
  (e.id << 24) ^ depth.to_int64()
}

///|
fn RewriteCache::acquire() -> RewriteCache {
  match rewrite_pool.pop() {
    Some(c) => c
    None =>
      {
        keys: FixedArray::make(64, -1L),
        vals: FixedArray::make(64, None),
        used: [],
      }
  }
}

///|
/// Clears the cache and returns it to the pool (unless it grew large).
fn RewriteCache::release(self : RewriteCache) -> Unit {
  if self.keys.length() > rewrite_cache_max {
    return
  }
  for i in self.used {
    self.keys[i] = -1L
    self.vals[i] = None
  }
  self.used.clear()
  rewrite_pool.push(self)
}

///|
fn rewrite_slot(key : Int64, mask : Int32) -> Int32 {
  mix(mix(0, (key >> 32).to_int()), key.to_int()) & mask
}

///|
fn RewriteCache::get(self : RewriteCache, key : Int64) -> Expr? {
  let mask = self.keys.length() - 1
  let mut i = rewrite_slot(key, mask)
  while self.keys[i] != -1L {
    if self.keys[i] == key {
      return self.vals[i]
    }
    i = (i + 1) & mask
  }
  None
}

///|
fn RewriteCache::set(self : RewriteCache, key : Int64, v : Expr) -> Unit {
  if (self.used.length() + 1) * 2 > self.keys.length() {
    let keys = self.keys
    let vals = self.vals
    let used = self.used.copy()
    self.keys = FixedArray::make(keys.length() * 2, -1L)
    self.vals = FixedArray::make(keys.length() * 2, None)
    self.used.clear()
    for i in used {
      self.place(keys[i], vals[i].unwrap())
    }
  }
  self.place(key, v)
}

///|
fn RewriteCache::place(self : RewriteCache, key : Int64, v : Expr) -> Unit {
  let mask = self.keys.length() - 1
  let mut i = rewrite_slot(key, mask)
  while self.keys[i] != -1L {
    i = (i + 1) & mask
  }
  self.keys[i] = key
  self.vals[i] = Some(v)
  self.used.push(i)
}

///|
/// Rebuilds e bottom-up. `f` is called on every subterm first (with the number
/// of binders above it); if it returns Some, that is the result. Results are
/// cached so shared subterms (exports are DAGs) are visited once; the cache is
/// only set up once a rewrite visits more than a few nodes, as most are small.
/// If `f` raises, the traversal stops and the error is propagated.
fn rewrite(e : Expr, f : (Expr, Int32) -> Expr? raise?) -> Expr raise? {
  let mut cache : RewriteCache? = None
  let mut budget = 32 // nodes to visit before caching
  fn visit(e : Expr, depth : Int32) -> Expr raise? {
    if f(e, depth) is Some(r) {
      return r
    }
    let key = rewrite_key(e, depth)
    match cache {
      Some(c) => if c.get(key) is Some(r) { return r }
      None => {
        budget -= 1
        if budget < 0 {
          cache = Some(RewriteCache::acquire())
        }
      }
    }
    let r = match e.node {
      App(g, a) => {
        let g1 = visit(g, depth)
        let a1 = visit(a, depth)
        if g1 == g && a1 == a {
          e
        } else {
          app(g1, a1)
        }
      }
      Lam(ty=t, body=b, ..) | Pi(ty=t, body=b, ..) =>
        e.with_binder(visit(t, depth), visit(b, depth + 1))
      Let(n, t, v, b) => {
        let (t1, v1, b1) = (
          visit(t, depth),
          visit(v, depth),
          visit(b, depth + 1),
        )
        if t1 == t && v1 == v && b1 == b {
          e
        } else {
          let_in(n, t1, v1, b1)
        }
      }
      Proj(n, i, s) => {
        let s1 = visit(s, depth)
        if s1 == s {
          e
        } else {
          proj(n, i, s1)
        }
      }
      _ => e
    }
    if cache is Some(c) {
      c.set(key, r)
    }
    r
  }

  defer (if cache is Some(c) { c.release() })
  visit(e, 0)
}

///|
/// Substitutes vs for the loose bound variables of body, with the last element
/// replacing #0 (the innermost binder), the one before it #1, and so on. Other
/// loose bound variables are shifted down. The vs must be closed.
/// (Lean: instantiate_rev.)
fn instantiate_rev(body : Expr, vs : ArrayView[Expr]) -> Expr {
  let n = vs.length()
  if n == 0 || body.bvar_range == 0 {
    return body
  }
  rewrite(body, (e, depth) => {
    if e.bvar_range <= depth {
      return Some(e)
    }
    match e.node {
      BVar(i) if i - depth < n => Some(vs[n - 1 - (i - depth)])
      BVar(i) => Some(bvar(i - n))
      _ => None
    }
  })
}

///|
/// Replaces bound variable 0 in body with v (which must be closed).
fn instantiate(body : Expr, v : Expr) -> Expr {
  instantiate_rev(body, [v])
}

///|
/// The inverse of instantiate_rev: replaces the free variable fvs[len-1] by #0,
/// fvs[len-2] by #1, and so on.
fn abstract_fvars(e : Expr, fvs : ArrayView[Expr]) -> Expr {
  let n = fvs.length()
  if n == 0 || !e.has_fvar {
    return e
  }
  rewrite(e, (x, depth) => {
    if !x.has_fvar {
      return Some(x)
    }
    guard x.node is FVar(_, _, _) else { return None }
    for j = n - 1; j >= 0; j = j - 1 {
      if fvs[j] == x {
        return Some(bvar(depth + n - 1 - j))
      }
    }
    Some(x)
  })
}

///|
/// Substitutes universe levels for universe parameters.
fn instantiate_lparams(
  e : Expr,
  names : Array[String],
  levels : Array[Level],
) -> Expr {
  if names.length() == 0 || !e.has_lparam {
    return e
  }
  rewrite(e, (x, _) => {
    if !x.has_lparam {
      return Some(x)
    }
    match x.node {
      Sort(l) => Some(sort(l.instantiate(names, levels)))
      Const(n, ls) => Some(cnst(n, ls.map(l => l.instantiate(names, levels))))
      _ => None
    }
  })
}

///|
/// Builds `Π (fvs...), body`, abstracting over the free variables.
fn mk_pi(fvs : ArrayView[Expr], body : Expr) -> Expr {
  mk_binders(pi, fvs, body)
}

///|
/// Builds `fun (fvs...) => body`.
fn mk_lam(fvs : ArrayView[Expr], body : Expr) -> Expr {
  mk_binders(lam, fvs, body)
}

///|
fn mk_binders(
  mk_binder : (String, Expr, Expr, BinderInfo) -> Expr,
  fvs : ArrayView[Expr],
  body : Expr,
) -> Expr {
  let mut r = abstract_fvars(body, fvs)
  for i = fvs.length() - 1; i >= 0; i = i - 1 {
    guard fvs[i].node is FVar(n, ty, bi) else {
      abort("mk_binders: not an fvar")
    }
    r = mk_binder(n, abstract_fvars(ty, fvs[:i]), r, bi)
  }
  r
}

///|
/// Whether some subterm of e satisfies pred. Stops at the first match; shared
/// subterms are visited once.
fn Expr::any(self : Expr, pred : (Expr) -> Bool) -> Bool {
  let visited : @hashset.HashSet[Int64] = @hashset.HashSet([])
  fn go(e : Expr) -> Bool {
    if pred(e) {
      return true
    }
    if visited.contains(e.id) {
      return false
    }
    visited.add(e.id)
    match e.node {
      App(f, a) => go(f) || go(a)
      Lam(ty=t, body=b, ..) | Pi(ty=t, body=b, ..) => go(t) || go(b)
      Let(_, t, v, b) => go(t) || go(v) || go(b)
      Proj(_, _, s) => go(s)
      _ => false
    }
  }

  go(self)
}

///|
/// The longest an expression is printed in an error message (in UTF-16 code
/// units, before the trailing `…`), so that huge terms do not swamp the output.
let max_expr_chars = 2000

///|
/// How deeply nested subterms are printed (deeper ones are shown as `…`), so
/// that printing does not exhaust the stack.
let max_print_depth = 1000

///|
/// How many characters before their first difference two mismatched
/// expressions are shown from (see `show_mismatch`).
let mismatch_context = 200

///|
/// Prints an expression for error messages. Bound variables are shown by the
/// name of their binder. At most `max_expr_chars` are printed.
pub impl Show for Expr with fn output(self, out) {
  out.write_string(self.render(max_expr_chars))
}

///|
/// Prints an expression, cut off with `…` after limit characters (and
/// `max_print_depth` levels of nesting). Printing stops there, so even a huge term (or one whose shared subterms unfold to
/// an exponential size) is printed quickly.
fn Expr::render(self : Expr, limit : Int32) -> String {
  let names : Array[String] = [] // binders in scope, innermost last
  let buf = StringBuilder()
  let mut len = 0
  let mut depth = 0
  fn write(s : String) -> Unit {
    if len <= limit {
      buf.write_string(s)
      len += s.length()
    }
  }

  fn pr(e : Expr) -> Unit {
    if len > limit {
      return
    }
    if depth >= max_print_depth {
      write("…")
      return
    }
    depth += 1
    match e.node {
      BVar(i) if i < names.length() => write(names[names.length() - 1 - i])
      BVar(i) => write("#\{i}")
      FVar(n, _, _) => write(n)
      Sort(l) => write("Sort \{l}")
      Const(n, []) => write(n)
      Const(n, ls) => {
        write(n)
        write(".{")
        write(ls.map(l => Show::to_string(l)).join(", "))
        write("}")
      }
      App(_, _) => {
        let (f, args) = e.app_args()
        write("(")
        pr(f)
        for a in args {
          write(" ")
          pr(a)
        }
        write(")")
      }
      Lam(name=n, ty=t, body=b, ..) | Pi(name=n, ty=t, body=b, ..) => {
        let is_pi = e.node is Pi(..)
        write(if is_pi { "((\{n} : " } else { "(fun (\{n} : " })
        pr(t)
        write(if is_pi { ") → " } else { ") => " })
        names.push(n)
        pr(b)
        names.pop() |> ignore
        write(")")
      }
      Let(n, t, v, b) => {
        write("(let \{n} : ")
        pr(t)
        write(" := ")
        pr(v)
        write("; ")
        names.push(n)
        pr(b)
        names.pop() |> ignore
        write(")")
      }
      NatLit(v) => write(v.to_string())
      StrLit(s) => write(s.escape())
      Proj(_, i, s) => {
        pr(s)
        write(".\{i + 1}")
      }
    }
    depth -= 1
  }

  pr(self)
  truncate(buf.to_string(), limit)
}

///|
/// s cut off with `…` after limit characters, if it is longer.
fn truncate(s : String, limit : Int32) -> String {
  if s.length() <= limit {
    return s
  }
  "\{s.clamped_view(end=char_boundary(s, limit))}…"
}

///|
/// i, or i - 1 if i is in the middle of a surrogate pair of s.
fn char_boundary(s : String, i : Int32) -> Int32 {
  if i > 0 && i < s.length() && s.code_unit_at(i).is_trailing_surrogate() {
    i - 1
  } else {
    i
  }
}

///|
/// Prints two expressions that were expected to be equal. If their printed
/// forms agree on a long prefix, both are shown from shortly before the first
/// difference, so that it is visible even when the terms are cut off.
fn show_mismatch(a : Expr, b : Expr) -> (String, String) {
  // Compare well beyond what is shown, then show a window of each.
  let limit = 32 * max_expr_chars
  let sa = a.render(limit)
  let sb = b.render(limit)
  let mut i = 0
  while i < sa.length() &&
        i < sb.length() &&
        sa.code_unit_at(i) == sb.code_unit_at(i) {
    i += 1
  }
  let start = if i > mismatch_context && (i < sa.length() || i < sb.length()) {
    char_boundary(sa, i - mismatch_context)
  } else {
    0
  }
  let window = (s : String) => {
    if start == 0 {
      truncate(s, max_expr_chars)
    } else {
      "…" + truncate(s.clamped_view(start~).to_owned(), max_expr_chars)
    }
  }
  (window(sa), window(sb))
}
