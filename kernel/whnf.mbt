///|
/// Reduces e to weak head normal form using beta, zeta (let), projection and
/// recursor (iota) reduction, but without unfolding definitions. With
/// cheap_proj, the structure of a projection is reduced only by whnf_core,
/// not by whnf (Lean: cheap_proj).
fn TypeChecker::whnf_core(
  self : TypeChecker,
  e : Expr,
  cheap_proj~ : Bool = false,
) -> Expr raise KernelError {
  guard e.node is (App(_, _) | Let(_, _, _, _) | Proj(_, _, _)) else {
    return e
  }
  let cache = if cheap_proj {
    self.whnf_core_cheap_cache
  } else {
    self.whnf_core_cache
  }
  if cache.get(e) is Some(r) {
    return r
  }
  self.enter()
  defer {
    self.depth -= 1
  }
  let r = match e.node {
    Let(_, _, v, body) => self.whnf_core(instantiate(body, v), cheap_proj~)
    Proj(_, idx, s) =>
      match self.reduce_proj(idx, s, cheap_proj~) {
        Some(v) => self.whnf_core(v, cheap_proj~)
        None => e
      }
    _ => {
      let (f0, args) = e.app_args()
      let f = self.whnf_core(f0, cheap_proj~)
      if f.node is Lam(..) {
        self.whnf_core(beta(f, args), cheap_proj~)
      } else if self.reduce_rec(f, args) is Some(v) {
        self.whnf_core(v, cheap_proj~)
      } else if f != f0 {
        self.whnf_core(mk_apps(f, args), cheap_proj~)
      } else {
        e
      }
    }
  }
  cache[e] = r
  r
}

///|
/// Reduces e to weak head normal form, unfolding definitions as needed.
fn TypeChecker::whnf(self : TypeChecker, e : Expr) -> Expr raise KernelError {
  if e.node
    is (Sort(_) | Pi(..) | Lam(..) | NatLit(_) | StrLit(_) | FVar(_, _, _)) {
    return e
  }
  if self.whnf_cache.get(e) is Some(r) {
    return r
  }
  self.enter()
  defer {
    self.depth -= 1
  }
  let mut r = e
  while true {
    r = self.whnf_core(r)
    if self.reduce_nat(r) is Some(v) {
      r = v
      break
    }
    match self.unfold_definition(r) {
      Some(v) => r = v
      None => break
    }
  }
  self.whnf_cache[e] = r
  r
}

///|
/// The definition at the head of e, if it can be unfolded.
fn TypeChecker::delta_info(self : TypeChecker, e : Expr) -> ConstantInfo? {
  guard e.head().node is Const(n, ls) &&
    self.env.get(n) is Some(info) &&
    info.unfoldable() &&
    info.level_params.length() == ls.length() else {
    return None
  }
  Some(info)
}

///|
/// Replaces the head constant of e by its definition (delta).
fn TypeChecker::unfold_definition(self : TypeChecker, e : Expr) -> Expr? {
  guard self.delta_info(e) is Some(info) else { return None }
  let (c, args) = e.app_args()
  Some(mk_apps(self.env.instantiate(info, c, true), args))
}

///|
/// Reduces `(C params fields).idx` to the field.
fn TypeChecker::reduce_proj(
  self : TypeChecker,
  idx : Int32,
  s : Expr,
  cheap_proj~ : Bool = false,
) -> Expr? raise KernelError {
  let s = if cheap_proj {
    self.whnf_core(s, cheap_proj=true)
  } else {
    self.whnf(s)
  }
  let s = match s {
    { node: StrLit(lit), .. } => self.whnf(str_lit_to_ctor(lit))
    s => s
  }
  let (c, args) = s.app_args()
  guard c.node is Const(n, _) && self.env.get(n) is Some({ kind: Ctor(cv), .. }) else {
    return None
  }
  args.get(cv.num_params + idx)
}

///|
/// Iota reduction: a recursor applied to a constructor application computes
/// by the matching recursor rule. Quot.lift and Quot.ind reduce on Quot.mk in
/// the same way.
fn TypeChecker::reduce_rec(
  self : TypeChecker,
  f : Expr,
  args : Array[Expr],
) -> Expr? raise KernelError {
  if f.node is Const(n, _) && self.env.get(n) is Some({ kind: Quot(k), .. }) {
    return self.reduce_quot(k, args)
  }
  guard f.node is Const(n, ls) &&
    self.env.get(n) is Some({ kind: Rec(rec), level_params, .. }) &&
    level_params.length() == ls.length() else {
    return None
  }
  let n_prefix = rec.num_params + rec.num_motives + rec.num_minors
  let major_idx = n_prefix + rec.num_indices
  guard args.get(major_idx) is Some(major) else { return None }
  let major = if rec.k { self.to_ctor_when_k(rec, major) } else { major }
  let major = match self.whnf(major) {
    { node: NatLit(v), .. } => nat_lit_to_ctor(v)
    { node: StrLit(s), .. } => self.whnf(str_lit_to_ctor(s))
    major => self.to_ctor_when_structure(rec.induct, major)
  }
  let (ctor, ctor_args) = major.app_args()
  guard ctor.node is Const(cn, _) &&
    rec.rules.search_by(r => r.ctor == cn) is Some(i) &&
    ctor_args.length() >= rec.rules[i].num_fields else {
    return None
  }
  let rule = rec.rules[i]
  let rhs = instantiate_lparams(rule.rhs, level_params, ls)
  let rhs = mk_apps(rhs, args[:n_prefix])
  let rhs = mk_apps(rhs, ctor_args[ctor_args.length() - rule.num_fields:])
  Some(mk_apps(rhs, args[major_idx + 1:]))
}

///|
/// For K-like inductives (e.g. Eq), any major premise whose type matches the
/// unique constructor's type can be treated as that constructor.
fn TypeChecker::to_ctor_when_k(
  self : TypeChecker,
  rec : RecVal,
  major : Expr,
) -> Expr raise KernelError {
  let ty = self.whnf(self.infer_type(major))
  let (head, args) = ty.app_args()
  guard head.node is Const(hn, hls) &&
    hn == rec.induct &&
    self.env.get(hn) is Some({ kind: Induct(ind), .. }) else {
    return major
  }
  let ctor = mk_apps(cnst(ind.ctors[0], hls), args[:rec.num_params])
  if self.is_def_eq(ty, self.infer_type(ctor)) {
    ctor
  } else {
    major
  }
}

///|
/// Eta-expands a value of a structure type into `C params (e.1) ... (e.n)` so
/// that the recursor can reduce on it.
fn TypeChecker::to_ctor_when_structure(
  self : TypeChecker,
  ind : String,
  e : Expr,
) -> Expr raise KernelError {
  guard self.env.structure_like(ind) is Some({ kind: Ctor(cv), name: ctor, .. }) else {
    return e
  }
  if e.head().node is Const(n, _) &&
    self.env.get(n) is Some({ kind: Ctor(_), .. }) {
    return e
  }
  let ty = self.whnf(self.infer_type(e))
  let (head, args) = ty.app_args()
  guard head.node is Const(hn, hls) && hn == ind && !self.is_prop(ty) else {
    return e
  }
  let mut r = mk_apps(cnst(ctor, hls), args)
  for i in 0..<cv.num_fields {
    r = app(r, proj(ind, i, e))
  }
  r
}

///|
/// Expands a string literal into `String.ofList [Char.ofNat c, ...]` with one
/// Nat literal per Unicode code point. (Lean: string_lit_to_constructor.)
fn str_lit_to_ctor(s : String) -> Expr {
  let char = cnst("Char", [])
  let cons = app(cnst("List.cons", [Zero]), char)
  let chars = s.iter().collect()
  let r = chars.rev_fold(init=app(cnst("List.nil", [Zero]), char), (r, c) => {
    let code = @bigint.BigInt::from_int(c.to_int())
    mk_apps(cons, [app(cnst("Char.ofNat", []), nat(code)), r])
  })
  app(cnst("String.ofList", []), r)
}

// Nat literals. Arithmetic on literals is computed directly instead of by
// unfolding the unary definitions (as the Lean kernel does with GMP).

///|
fn nat_lit_to_ctor(v : @bigint.BigInt) -> Expr {
  if v.is_zero() {
    cnst("Nat.zero", [])
  } else {
    app(cnst("Nat.succ", []), nat(v - 1N))
  }
}

///|
fn bool_const(b : Bool) -> Expr {
  cnst(if b { "Bool.true" } else { "Bool.false" }, [])
}

///|
let nat_binops : Set[String] = Set([
  "Nat.add", "Nat.sub", "Nat.mul", "Nat.div", "Nat.mod", "Nat.gcd", "Nat.land", "Nat.lor",
  "Nat.xor", "Nat.pow", "Nat.shiftLeft", "Nat.shiftRight", "Nat.beq", "Nat.ble",
])

///|
/// Bounds exponents and shift amounts, so a single step cannot produce an
/// enormous number.
let max_nat_exp : @bigint.BigInt = 16777216N // 2^24

///|
/// Evaluates a binary Nat operation on literals; None means "do not reduce".
fn nat_binop(op : String, a : @bigint.BigInt, b : @bigint.BigInt) -> Expr? {
  let r = match op {
    "Nat.add" => a + b
    "Nat.sub" => if a < b { 0N } else { a - b }
    "Nat.mul" => a * b
    "Nat.div" => if b.is_zero() { 0N } else { a / b }
    "Nat.mod" => if b.is_zero() { a } else { a % b }
    "Nat.gcd" => gcd(a, b)
    "Nat.land" => a & b
    "Nat.lor" => a | b
    "Nat.xor" => a ^ b
    "Nat.pow" if b < max_nat_exp => a.pow(b)
    "Nat.shiftLeft" if b < max_nat_exp => a << b.to_int()
    "Nat.shiftRight" => if b < max_nat_exp { a >> b.to_int() } else { 0N }
    "Nat.beq" => return Some(bool_const(a == b))
    "Nat.ble" => return Some(bool_const(a <= b))
    _ => return None
  }
  Some(nat(r))
}

///|
fn gcd(a : @bigint.BigInt, b : @bigint.BigInt) -> @bigint.BigInt {
  if b.is_zero() {
    a
  } else {
    gcd(b, a % b)
  }
}

///|
fn TypeChecker::whnf_nat(
  self : TypeChecker,
  e : Expr,
) -> @bigint.BigInt? raise KernelError {
  // Like Lean, Nat.zero counts as the literal 0.
  match self.whnf(e).node {
    NatLit(v) => Some(v)
    Const("Nat.zero", _) => Some(0N)
    _ => None
  }
}

///|
/// Evaluates Nat.succ and binary Nat operations on literals.
fn TypeChecker::reduce_nat(
  self : TypeChecker,
  e : Expr,
) -> Expr? raise KernelError {
  guard e.head().node is Const(n, []) &&
    n.has_prefix("Nat.") &&
    self.env.get("Nat") is Some(_) else {
    return None
  }
  match e.app_args().1 {
    [a] if n == "Nat.succ" => self.whnf_nat(a).map(v => nat(v + 1N))
    [a] if n == "Nat.log2" =>
      self
      .whnf_nat(a)
      .map(v => nat(@bigint.BigInt::from_int((v.bit_length() - 1).max(0))))
    [a, b] if nat_binops.contains(n) =>
      match (self.whnf_nat(a), self.whnf_nat(b)) {
        (Some(x), Some(y)) => nat_binop(n, x, y)
        _ => None
      }
    _ => None
  }
}
