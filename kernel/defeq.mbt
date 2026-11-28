///|
/// Decides whether t and s are definitionally equal.
/// (Lean: type_checker::is_def_eq_core.)
fn TypeChecker::is_def_eq(
  self : TypeChecker,
  t : Expr,
  s : Expr,
) -> Bool raise KernelError {
  if self.quick_is_def_eq(t, s) is Some(r) {
    return r
  }
  if self.eqv_cache.get((t, s)) is Some(r) {
    return r
  }
  self.enter()
  defer {
    self.depth -= 1
  }
  let r = self.is_def_eq_core(t, s)
  self.eqv_cache[(t, s)] = r
  r
}

///|
/// Cases that need no reduction. None means undecided.
fn TypeChecker::quick_is_def_eq(
  self : TypeChecker,
  t : Expr,
  s : Expr,
) -> Bool? raise KernelError {
  if t == s { // hash-consed: identity is structural equality
    return Some(true)
  }
  match (t.node, s.node) {
    (Sort(a), Sort(b)) => Some(a.equiv(b))
    (Lam(..), Lam(..)) | (Pi(..), Pi(..)) => Some(self.is_def_eq_binders(t, s))
    (NatLit(a), NatLit(b)) => Some(a == b)
    (StrLit(a), StrLit(b)) => Some(a == b)
    _ => None
  }
}

///|
/// Compares two lambdas (or two Pis) binder by binder, opening all binders
/// with a single substitution at the end. Binder types that are identical
/// before instantiation need not be compared.
fn TypeChecker::is_def_eq_binders(
  self : TypeChecker,
  t : Expr,
  s : Expr,
) -> Bool raise KernelError {
  let subst = []
  let mut t = t
  let mut s = s
  while (t.node, s.node)
        is ((Lam(name=n, ty=tt, body=tb, info=bi), Lam(ty=st, body=sb, ..))
        | (Pi(name=n, ty=tt, body=tb, info=bi), Pi(ty=st, body=sb, ..))) {
    let ty = instantiate_rev(tt, subst)
    if tt != st && !self.is_def_eq(ty, instantiate_rev(st, subst)) {
      return false
    }
    subst.push(fvar(n, ty, bi))
    t = tb
    s = sb
  }
  self.is_def_eq(instantiate_rev(t, subst), instantiate_rev(s, subst))
}

///|
/// The slow path: reduce both sides step by step and compare.
/// (Lean: type_checker::is_def_eq_core.)
fn TypeChecker::is_def_eq_core(
  self : TypeChecker,
  t : Expr,
  s : Expr,
) -> Bool raise KernelError {
  // Like Lean, reduce projections only with whnf_core here (cheap_proj), so
  // that `a.i =?= b.i` can be decided by unfolding a and b lazily instead of
  // fully reducing them up front.
  let t = self.whnf_core(t, cheap_proj=true)
  let s = self.whnf_core(s, cheap_proj=true)
  if self.quick_is_def_eq(t, s) is Some(r) {
    return r
  }
  // Proof irrelevance: any two proofs of the same proposition are equal.
  let tt = self.infer_type(t)
  if self.is_prop(tt) {
    return self.is_def_eq(tt, self.infer_type(s))
  }
  if self.is_def_eq_nat(t, s) is Some(r) {
    return r
  }
  let (r, t, s) = self.lazy_delta_reduction(t, s)
  if r is Some(r) {
    return r
  }
  if (t.node, s.node) is (Proj(_, i, a), Proj(_, j, b)) &&
    i == j &&
    self.lazy_delta_proj_reduction(a, b, i) {
    return true
  }
  // Now reduce projections fully.
  let t1 = self.whnf_core(t)
  let s1 = self.whnf_core(s)
  if t1 != t || s1 != s {
    return self.is_def_eq(t1, s1)
  }
  self.is_def_eq_unfolded(t, s)
}

///|
priv enum DeltaStep {
  Continue
  Stuck // neither side can be unfolded
  Equal
  Different
}

///|
/// Unfolds definitions step by step, always unfolding the side with the
/// greater definitional height first, until the two sides are decided equal
/// or different, or neither can be unfolded further; then returns None and
/// the unfolded terms. (Lean: lazy_delta_reduction.)
fn TypeChecker::lazy_delta_reduction(
  self : TypeChecker,
  t : Expr,
  s : Expr,
) -> (Bool?, Expr, Expr) raise KernelError {
  let mut t = t
  let mut s = s
  for ;; {
    if self.is_def_eq_nat(t, s) is Some(r) {
      return (Some(r), t, s)
    }
    // Like Lean, only evaluate closed Nat terms here: with free variables,
    // evaluating e.g. the argument of `Nat.succ` could recurse very deeply.
    if !t.has_fvar && !s.has_fvar {
      if self.reduce_nat(t) is Some(v) {
        return (Some(self.is_def_eq(v, s)), t, s)
      }
      if self.reduce_nat(s) is Some(v) {
        return (Some(self.is_def_eq(t, v)), t, s)
      }
    }
    let (r, t1, s1) = self.lazy_delta_step(t, s)
    t = t1
    s = s1
    match r {
      Continue => ()
      Stuck => return (None, t, s)
      Equal => return (Some(true), t, s)
      Different => return (Some(false), t, s)
    }
  }
}

///|
/// One step of lazy delta reduction. (Lean: lazy_delta_reduction_step.)
fn TypeChecker::lazy_delta_step(
  self : TypeChecker,
  t : Expr,
  s : Expr,
) -> (DeltaStep, Expr, Expr) raise KernelError {
  let (t, s) = match (self.delta_info(t), self.delta_info(s)) {
    (None, None) => return (Stuck, t, s)
    // Like Lean, if the other side is a projection application, reduce that
    // first instead of unfolding a possibly expensive definition.
    (Some(_), None) =>
      match self.try_unfold_proj_app(s) {
        Some(s) => (t, s)
        None => (self.unfold(t), s)
      }
    (None, Some(_)) =>
      match self.try_unfold_proj_app(t) {
        Some(t) => (t, s)
        None => (t, self.unfold(s))
      }
    (Some(dt), Some(ds)) if dt.rank() == ds.rank() => {
      // Same height. If it is the same regular definition, try the
      // arguments first. Like Lean, not for abbreviations (e.g. structure
      // projections): their arguments may differ while the results agree,
      // and comparing them can force huge structural Nat computations
      // under binders, where literal arithmetic does not apply.
      if dt.name == ds.name &&
        dt.kind is Defn(_, Regular(_)) &&
        self.is_def_eq_same_head(t, s) {
        return (Equal, t, s)
      }
      (self.unfold(t), self.unfold(s))
    }
    (Some(dt), Some(ds)) if ds.rank() > dt.rank() => (t, self.unfold(s))
    _ => (self.unfold(t), s)
  }
  match self.quick_is_def_eq(t, s) {
    Some(true) => (Equal, t, s)
    Some(false) => (Different, t, s)
    None => (Continue, t, s)
  }
}

///|
/// `a.i =?= b.i`: unfolds a and b lazily until they are decided equal, or
/// else compares their i-th fields. (Lean: lazy_delta_proj_reduction.)
fn TypeChecker::lazy_delta_proj_reduction(
  self : TypeChecker,
  a : Expr,
  b : Expr,
  idx : Int32,
) -> Bool raise KernelError {
  let mut a = a
  let mut b = b
  for ;; {
    let (r, a1, b1) = self.lazy_delta_step(a, b)
    a = a1
    b = b1
    match r {
      Continue => ()
      Equal => return true
      Stuck | Different =>
        return match (self.proj_field(a, idx), self.proj_field(b, idx)) {
          (Some(x), Some(y)) => self.is_def_eq(x, y)
          _ => self.is_def_eq(a, b)
        }
    }
  }
}

///|
/// The idx-th field of e if e is a constructor application (or a string
/// literal). (Lean: reduce_proj_core.)
fn TypeChecker::proj_field(
  self : TypeChecker,
  e : Expr,
  idx : Int32,
) -> Expr? raise KernelError {
  let e = if e.node is StrLit(lit) {
    self.whnf(str_lit_to_ctor(lit))
  } else {
    e
  }
  let (c, args) = e.app_args()
  guard c.node is Const(n, _) && self.env.get(n) is Some({ kind: Ctor(cv), .. }) else {
    return None
  }
  args.get(cv.num_params + idx)
}

///|
/// Reduces e with whnf_core if it is a projection applied to arguments.
/// (Lean: try_unfold_proj_app.)
fn TypeChecker::try_unfold_proj_app(
  self : TypeChecker,
  e : Expr,
) -> Expr? raise KernelError {
  guard e.head().node is Proj(_, _, _) else { return None }
  let r = self.whnf_core(e)
  if r != e {
    Some(r)
  } else {
    None
  }
}

///|
/// `c.{us} as =?= c.{vs} bs` by comparing the levels and arguments.
fn TypeChecker::is_def_eq_same_head(
  self : TypeChecker,
  t : Expr,
  s : Expr,
) -> Bool raise KernelError {
  let (tf, targs) = t.app_args()
  let (sf, sargs) = s.app_args()
  guard tf.node is Const(_, tls) && sf.node is Const(_, sls) else {
    return false
  }
  if targs.length() != sargs.length() || self.same_head_failed.contains((t, s)) {
    return false
  }
  // Like Lean (is_def_eq_args), compare the arguments from last to first,
  // and remember failures.
  let mut ok = levels_equiv(tls, sls)
  for i = targs.length() - 1; ok && i >= 0; i = i - 1 {
    ok = self.is_def_eq(targs[i], sargs[i])
  }
  if !ok {
    self.same_head_failed.add((t, s))
  }
  ok
}

///|
fn TypeChecker::unfold(self : TypeChecker, e : Expr) -> Expr raise KernelError {
  self.whnf_core(self.unfold_definition(e).unwrap(), cheap_proj=true)
}

///|
/// Compares two terms in whnf whose heads cannot be unfolded.
fn TypeChecker::is_def_eq_unfolded(
  self : TypeChecker,
  t : Expr,
  s : Expr,
) -> Bool raise KernelError {
  if self.is_def_eq_nat(t, s) is Some(r) {
    return r
  }
  match (t.node, s.node) {
    (Const(a, als), Const(b, bls)) if a == b && levels_equiv(als, bls) =>
      return true
    (Proj(_, i, a), Proj(_, j, b)) if i == j && self.is_def_eq(a, b) =>
      return true
    _ => ()
  }
  self.is_def_eq_app(t, s) ||
  self.try_eta_expansion(t, s) ||
  self.try_eta_expansion(s, t) ||
  self.try_eta_struct(t, s) ||
  self.try_eta_struct(s, t) ||
  self.try_str_lit_expansion(t, s) ||
  self.try_str_lit_expansion(s, t) ||
  self.is_def_eq_unit_like(t, s)
}

///|
/// "abc" =?= String.ofList l  becomes
/// String.ofList [Char.ofNat 97, ...] =?= String.ofList l.
fn TypeChecker::try_str_lit_expansion(
  self : TypeChecker,
  t : Expr,
  s : Expr,
) -> Bool raise KernelError {
  guard t.node is StrLit(lit) &&
    s.node is App(f, _) &&
    f == cnst("String.ofList", []) else {
    return false
  }
  self.is_def_eq(self.whnf(str_lit_to_ctor(lit)), s)
}

///|
fn TypeChecker::is_def_eq_args(
  self : TypeChecker,
  as_ : Array[Expr],
  bs : Array[Expr],
) -> Bool raise KernelError {
  if as_.length() != bs.length() {
    return false
  }
  for i, a in as_ {
    if !self.is_def_eq(a, bs[i]) {
      return false
    }
  }
  true
}

///|
fn TypeChecker::is_def_eq_app(
  self : TypeChecker,
  t : Expr,
  s : Expr,
) -> Bool raise KernelError {
  guard t.node is App(_, _) && s.node is App(_, _) else { return false }
  let (tf, targs) = t.app_args()
  let (sf, sargs) = s.app_args()
  targs.length() == sargs.length() &&
  self.is_def_eq(tf, sf) &&
  self.is_def_eq_args(targs, sargs)
}

///|
/// `(fun x => b) =?= s` becomes `(fun x => b) =?= (fun x => s x)`.
fn TypeChecker::try_eta_expansion(
  self : TypeChecker,
  t : Expr,
  s : Expr,
) -> Bool raise KernelError {
  guard t.node is Lam(..) && !(s.node is Lam(..)) else { return false }
  guard self.whnf(self.infer_type(s)).node is Pi(name=n, ty=dom, info=bi, ..) else {
    return false
  }
  self.is_def_eq(t, lam(n, dom, app(s, bvar(0)), bi))
}

///|
/// `t =?= C params f1 ... fn` becomes `t.i =?= fi` for each field.
fn TypeChecker::try_eta_struct(
  self : TypeChecker,
  t : Expr,
  s : Expr,
) -> Bool raise KernelError {
  let (c, args) = s.app_args()
  guard c.node is Const(n, _) &&
    self.env.get(n) is Some({ kind: Ctor(cv), .. }) &&
    self.env.structure_like(cv.induct) is Some(_) &&
    args.length() == cv.num_params + cv.num_fields else {
    return false
  }
  if !self.is_def_eq(self.infer_type(t), self.infer_type(s)) {
    return false
  }
  for i in 0..<cv.num_fields {
    if !self.is_def_eq(proj(cv.induct, i, t), args[cv.num_params + i]) {
      return false
    }
  }
  true
}

///|
/// All values of a structure with no fields are equal.
fn TypeChecker::is_def_eq_unit_like(
  self : TypeChecker,
  t : Expr,
  s : Expr,
) -> Bool raise KernelError {
  let tt = self.whnf(self.infer_type(t))
  guard tt.head().node is Const(n, _) &&
    self.env.structure_like(n)
    is Some({ kind: Ctor({ num_fields: 0, .. }), .. }) else {
    return false
  }
  self.is_def_eq(tt, self.infer_type(s))
}

///|
/// Relates literals to Nat.zero / Nat.succ: 0 =?= Nat.zero, and
/// n+1 =?= Nat.succ m as n =?= m.
fn TypeChecker::is_def_eq_nat(
  self : TypeChecker,
  t : Expr,
  s : Expr,
) -> Bool? raise KernelError {
  match (nat_pred(t), nat_pred(s)) {
    (Some(a), Some(b)) => Some(self.is_def_eq(a, b))
    _ => if is_nat_zero(t) && is_nat_zero(s) { Some(true) } else { None }
  }
}

///|
/// n for a literal n+1 or for `Nat.succ n`.
fn nat_pred(e : Expr) -> Expr? {
  match e.node {
    NatLit(v) if !v.is_zero() => Some(nat(v - 1N))
    App({ node: Const("Nat.succ", _), .. }, n) => Some(n)
    _ => None
  }
}

///|
fn is_nat_zero(e : Expr) -> Bool {
  match e.node {
    NatLit(v) => v.is_zero()
    Const("Nat.zero", _) => true
    _ => false
  }
}
