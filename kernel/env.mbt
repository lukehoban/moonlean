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
  self.kind is (Defn(_, _) | Thm(_))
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
  consts : @hashmap.HashMap[String, ConstantInfo]
  // Types (false) and values (true) of constants instantiated at particular
  // universe levels. Const nodes are hash-consed, so the node identifies them.
  inst_cache : @hashmap.HashMap[(Expr, Bool), Expr]
}

///|
pub fn Env::new() -> Env {
  { consts: @hashmap.HashMap([]), inst_cache: @hashmap.HashMap([]), }
}

///|
pub fn Env::get(self : Env, n : String) -> ConstantInfo? {
  self.consts.get(n)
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
  let e = if value { info.value().unwrap() } else { info.ty }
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
pub fn Env::add(self : Env, d : Decl) -> Unit raise KernelError {
  self.add_decl(d) catch {
    KernelError(msg) => raise KernelError("\{d.name()}: \{msg}")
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
      self.consts[c.name] = c
    }
    Inductive(types, ctors, recs) => self.add_inductive(types, ctors, recs)
  }
}

///|
fn Env::check_fresh(self : Env, n : String) -> Unit raise KernelError {
  if self.consts.contains(n) {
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
    fail("value has type\n  \{vt}\nbut is expected to have type\n  \{ty}")
  }
}

///|
/// The constructor of n, if n is a non-recursive inductive with one
/// constructor and no indices.
fn Env::structure_like(self : Env, n : String) -> ConstantInfo? {
  guard self.get(n) is Some({ kind: Induct(i), .. }) &&
    i.ctors is [c] &&
    i.num_indices == 0 &&
    !i.is_rec else {
    return None
  }
  self.get(c)
}
