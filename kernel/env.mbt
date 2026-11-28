///|
/// Reducibility hints guide which side of a definitional equality problem is
/// unfolded first: the definition with the larger height.
pub(all) enum Hints {
  OpaqueHint
  Regular(Int32)
  Abbrev
}

///|
fn Hints::rank(self : Hints) -> Int32 {
  match self {
    OpaqueHint => 0
    Regular(h) => h + 1
    Abbrev => 2147483647
  }
}

///|
/// A constant: checked in the environment, or (as a declaration) not yet.
pub(all) struct ConstantInfo {
  name : String
  level_params : Array[String]
  ty : Expr
  kind : ConstKind
}

///|
pub(all) enum ConstKind {
  Axiom
  Defn(Expr, Hints)
  Thm(Expr)
  // A checked theorem whose value was dropped (see `Env::drop_theorem_values`)
  ThmDropped
  Opaque(Expr)
  Induct(InductVal)
  Ctor(CtorVal)
  Rec(RecVal)
  Quot(QuotKind) // a built-in quotient constant
}

///|
pub(all) struct InductVal {
  num_params : Int32
  num_indices : Int32
  all : Array[String] // the types of the mutual group
  ctors : Array[String]
  num_nested : Int32
  is_rec : Bool
  is_reflexive : Bool
}

///|
pub(all) struct CtorVal {
  induct : String
  idx : Int32
  num_params : Int32
  num_fields : Int32
}

///|
pub(all) struct RecVal {
  induct : String
  num_params : Int32
  num_indices : Int32
  num_motives : Int32
  num_minors : Int32
  rules : Array[RecRule]
  k : Bool // supports K-like reduction (e.g. Eq.rec)
}

///|
pub(all) struct RecRule {
  ctor : String
  num_fields : Int32
  rhs : Expr
}

///|
/// An (unchecked) input to `Env::add`. An inductive declaration comes with the
/// recursor claimed by the exporter: the kernel regenerates the recursor
/// itself and only accepts the declaration if the claimed one matches.
pub(all) enum Decl {
  Single(ConstantInfo) // axiom, definition, theorem or opaque
  Inductive(Array[ConstantInfo], Array[ConstantInfo], Array[ConstantInfo]) // types, ctors, recs
}

///|
pub fn Decl::name(self : Decl) -> String {
  match self {
    Single(c) => c.name
    Inductive(types, _, _) => types.get(0).map(t => t.name).unwrap_or("")
  }
}

///|
/// The names of the constants the declaration adds.
pub fn Decl::constants(self : Decl) -> Array[String] {
  match self {
    Single(c) => [c.name]
    Inductive(types, ctors, recs) => [..types, ..ctors, ..recs].map(c => c.name)
  }
}

///|
/// The value of a definition, theorem or opaque.
fn ConstantInfo::value(self : ConstantInfo) -> Expr? {
  match self.kind {
    Defn(v, _) | Thm(v) | Opaque(v) => Some(v)
    _ => None
  }
}

///|
/// Whether delta reduction may unfold this constant.
fn ConstantInfo::unfoldable(self : ConstantInfo) -> Bool {
  self.kind is (Defn(_, _) | Thm(_) | ThmDropped)
}

///|
fn ConstantInfo::rank(self : ConstantInfo) -> Int32 {
  match self.kind {
    Defn(_, h) => h.rank()
    _ => 0
  }
}

///|
pub struct Env {
  consts : @hashmap.HashMap[String, Entry]
  // Types (false) and values (true) of constants instantiated at particular
  // universe levels. Const nodes are hash-consed, so the node identifies them.
  inst_cache : @hashmap.HashMap[(Expr, Bool), Expr]
  added : Array[String] // constants added by the current declaration
  max_depth : Int32 // see TypeChecker::enter
  // Declarations are numbered in the order they are added (see `check`).
  mut count : Int32 // declarations added so far
  mut pos : Int32 // the number of the declaration being added or checked
  mut limit : Int32 // constants of declarations numbered limit or later are hidden
  // Gets back the value of a theorem dropped after checking, if set.
  mut theorem_value : ((String) -> Expr)?
}

///|
/// A constant and the number of the declaration that added it.
struct Entry {
  info : ConstantInfo
  pos : Int32
}

///|
/// A new, empty environment. max_depth bounds how deeply type inference,
/// reduction and definitional equality checks may nest while checking a
/// declaration. A declaration that needs more fails with "deep recursion",
/// rather than overflowing the stack and crashing. The default suits the
/// target's default stack, which runs out at around 21,000 nested calls
/// (native, 8 MB), 380 (JavaScript) and 570 (wasm-gc). Checking all of Init
/// and Std needs about 6,200.
pub fn Env::new(max_depth~ : Int32 = default_max_depth) -> Env {
  {
    consts: @hashmap.HashMap([]),
    inst_cache: @hashmap.HashMap([]),
    added: [],
    max_depth,
    count: 0,
    pos: 0,
    limit: 2147483647,
    theorem_value: None,
  }
}

///|
/// Makes the environment keep only the types of theorems: once a theorem has
/// been checked, its value (the proof, usually most of an export) is dropped.
/// Nothing else refers to it, but the kernel may still unfold a theorem, as
/// Lean's does; value(name) must then build it again (the export parser can,
/// see `@export.Parser::new`).
pub fn Env::drop_theorem_values(self : Env, value : (String) -> Expr) -> Unit {
  self.theorem_value = Some(value)
}

///|
/// c as stored in the environment: without its value if it is a theorem and
/// theorem values are dropped.
fn Env::stored(self : Env, c : ConstantInfo) -> ConstantInfo {
  if c.kind is Thm(_) && self.theorem_value is Some(_) {
    { ..c, kind: ThmDropped, }
  } else {
    c
  }
}

///|
pub fn Env::get(self : Env, n : String) -> ConstantInfo? {
  match self.consts.get(n) {
    Some(e) if e.pos < self.limit => Some(e.info)
    _ => None
  }
}

///|
fn Env::set_const(self : Env, c : ConstantInfo) -> Unit {
  self.consts[c.name] = { info: self.stored(c), pos: self.pos, }
  self.added.push(c.name)
}

///|
/// The terms stored in a constant.
fn ConstantInfo::exprs(self : ConstantInfo) -> Array[Expr] {
  let es = [self.ty]
  match self.kind {
    Defn(v, _) | Thm(v) | Opaque(v) => es.push(v)
    Rec(r) =>
      for rule in r.rules {
        es.push(rule.rhs)
      }
    _ => ()
  }
  es
}

///|
/// A constant that the type or value of this one refers to and satisfies
/// pred, if any.
pub fn ConstantInfo::mentions(
  self : ConstantInfo,
  pred : (String) -> Bool,
) -> String? {
  let mut found = None
  for e in self.exprs() {
    if e.any(e => {
        if e.node is Const(n, _) && pred(n) {
          found = Some(n)
          true
        } else {
          false
        }
      }) {
      break
    }
  }
  found
}

///|
/// Removes constant n (used to roll back a failed or rewritten inductive
/// declaration). Cached instantiations may refer to it, so they are dropped.
fn Env::remove(self : Env, n : String) -> Unit {
  self.consts.remove(n)
  self.inst_cache.clear()
}

///|
/// The type (or value) of info at the universe levels of the Const node c.
fn Env::instantiate(
  self : Env,
  info : ConstantInfo,
  c : Expr,
  value : Bool,
) -> Expr {
  if self.inst_cache.get((c, value)) is Some(r) {
    return r
  }
  guard c.node is Const(_, levels) else { abort("instantiate: not a Const") }
  let e = match (value, info.kind, self.theorem_value) {
    (false, _, _) => info.ty
    (true, ThmDropped, Some(f)) => f(info.name)
    (true, _, _) => info.value().unwrap()
  }
  let r = instantiate_lparams(e, info.level_params, levels)
  self.inst_cache[(c, value)] = r
  r
}

///|
/// A type checking failure.
pub suberror KernelError {
  KernelError(String)
}

///|
fn[T] fail(msg : String) -> T raise KernelError {
  raise KernelError(msg)
}

///|
/// Type checks a declaration and, if it is valid, adds it to the environment.
/// Terms created while checking are interned in a scratch generation that is
/// dropped afterwards, except for the terms of the constants that were added;
/// caches that may refer to scratch terms are cleared with it.
pub fn Env::add(self : Env, d : Decl) -> Unit raise KernelError {
  self.pos = self.count
  self.count += 1
  self.run(d)
}

///|
/// The number `add` or `add_trusted` gives the next declaration.
pub fn Env::next_pos(self : Env) -> Int32 {
  self.count
}

///|
/// Checks declaration d, which was added (unchecked) by `add_trusted` as
/// declaration number pos, against only the constants added before it, as
/// `add` would have then. This lets declarations be checked out of order, once
/// the whole export has been read (see `moonlean -j`).
pub fn Env::check(self : Env, d : Decl, pos : Int32) -> Unit raise KernelError {
  self.pos = pos
  self.limit = pos
  self.inst_cache.clear()
  defer {
    self.limit = 2147483647
  }
  self.run(d)
}

///|
fn Env::run(self : Env, d : Decl) -> Unit raise KernelError {
  self.in_scratch(d, () => self.add_decl(d))
}

///|
/// Runs add (which adds d's constants) in a scratch generation, keeping the
/// terms of the constants it added.
fn Env::in_scratch(
  self : Env,
  d : Decl,
  add : () -> Unit raise KernelError,
) -> Unit raise KernelError {
  begin_scratch()
  let error = try {
    add()
    None
  } catch {
    KernelError(msg) => Some(msg)
  }
  let roots = []
  for n in self.added {
    if self.get(n) is Some(c) {
      roots.append(c.exprs())
    }
  }
  self.added.clear()
  self.inst_cache.clear()
  end_scratch(roots)
  if error is Some(msg) {
    raise KernelError("\{d.name()}: \{msg}")
  }
}

///|
/// Adds a declaration without checking its type and value, which may be
/// checked later with `check` (as by `moonlean -j`, in other processes). Only axioms, definitions, theorems and opaques are trusted: they are added
/// exactly as `add` would add them. Inductives (whose constants are generated)
/// and quotients are cheap to check and always go through `add`.
pub fn Env::add_trusted(self : Env, d : Decl) -> Unit raise KernelError {
  match d {
    Single({ kind: Quot(_), .. }) | Inductive(_, _, _) => self.add(d)
    Single(c) => {
      self.check_fresh(c.name) catch {
        KernelError(msg) => raise KernelError("\{c.name}: \{msg}")
      }
      self.consts[c.name] = { info: c, pos: self.count, }
      self.count += 1
    }
  }
}

///|
fn Env::add_decl(self : Env, d : Decl) -> Unit raise KernelError {
  match d {
    Single({ kind: Quot(k), .. } as c) => self.add_quot(k, c)
    Single(c) => {
      let tc = self.check_header(c.name, c.level_params, c.ty)
      if c.kind is Thm(_) && !tc.is_prop(c.ty) {
        fail("type of theorem is not a proposition: \{c.ty}")
      }
      if c.value() is Some(v) {
        self.check_value(c.level_params, c.ty, v)
      }
      self.set_const(c)
    }
    Inductive(types, ctors, recs) => self.add_inductive(types, ctors, recs)
  }
}

///|
fn Env::check_fresh(self : Env, n : String) -> Unit raise KernelError {
  if self.get(n) is Some(_) {
    fail("\{n} has already been declared")
  }
}

///|
fn check_distinct(lps : Array[String]) -> Unit raise KernelError {
  for i, n in lps {
    if lps[:i].contains(n) {
      fail("duplicate universe parameter \{n}")
    }
  }
}

///|
/// Checks that the name is new and the type is a well-formed type.
fn Env::check_header(
  self : Env,
  n : String,
  lps : Array[String],
  ty : Expr,
) -> TypeChecker raise KernelError {
  self.check_fresh(n)
  check_distinct(lps)
  let tc = TypeChecker::new(self, lps)
  tc.ensure_sort(tc.infer(ty)) |> ignore
  tc
}

///|
/// Checks that value has type ty.
fn Env::check_value(
  self : Env,
  lps : Array[String],
  ty : Expr,
  value : Expr,
) -> Unit raise KernelError {
  let tc = TypeChecker::new(self, lps)
  let vt = tc.infer(value)
  if !tc.is_def_eq(vt, ty) {
    let (vt, ty) = show_mismatch(vt, ty)
    fail("value has type\n  \{vt}\nbut is expected to have type\n  \{ty}")
  }
}

///|
/// The constructor of n, if n is an inductive with one constructor and no
/// indices. It may be recursive: this is what projections require (Lean's
/// `infer_proj`).
fn Env::single_ctor_no_indices(self : Env, n : String) -> ConstantInfo? {
  guard self.get(n) is Some({ kind: Induct(i), .. }) &&
    i.ctors is [c] &&
    i.num_indices == 0 else {
    return None
  }
  self.get(c)
}

///|
/// The constructor of n, if n is a non-recursive inductive with one
/// constructor and no indices (Lean's `is_structure_like`), as required for
/// structure eta.
fn Env::structure_like(self : Env, n : String) -> ConstantInfo? {
  guard self.get(n) is Some({ kind: Induct(i), .. }) && !i.is_rec else {
    return None
  }
  self.single_ctor_no_indices(n)
}
