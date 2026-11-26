// Quotient types are built into the kernel (Lean: quot.cpp). The exporter
// lists the four constants with their types; the kernel builds each type
// itself and accepts the declaration only if the exported type is the same.
//
//   Quot.{u}      {α : Sort u} (r : α → α → Prop) : Sort u
//   Quot.mk.{u}   {α : Sort u} (r : α → α → Prop) (a : α) : Quot r
//   Quot.lift.{u,v} {α : Sort u} {r : α → α → Prop} {β : Sort v} (f : α → β) :
//                   (∀ a b : α, r a b → f a = f b) → Quot r → β
//   Quot.ind.{u}  {α : Sort u} {r : α → α → Prop} {β : Quot r → Prop} :
//                   (∀ a : α, β (Quot.mk r a)) → ∀ q : Quot r, β q
//
// Quot.sound is an ordinary axiom. Reduction:
//
//   Quot.lift f h (Quot.mk r a) ~> f a
//   Quot.ind h (Quot.mk r a)    ~> h a

///|
#derive(Eq)
pub(all) enum QuotKind {
  QuotType
  QuotMk
  QuotLift
  QuotInd
}

///|
fn QuotKind::name(self : QuotKind) -> String {
  match self {
    QuotType => "Quot"
    QuotMk => "Quot.mk"
    QuotLift => "Quot.lift"
    QuotInd => "Quot.ind"
  }
}

///|
fn Env::add_quot(
  self : Env,
  k : QuotKind,
  c : ConstantInfo,
) -> Unit raise KernelError {
  if c.name != k.name() {
    fail("unexpected quotient constant name")
  }
  let want = if k == QuotLift { 2 } else { 1 }
  if c.level_params.length() != want {
    fail("\{c.name} should have \{want} universe parameters")
  }
  if k == QuotType {
    self.check_eq_for_quot()
  }
  let expected = quot_type(k, c.level_params)
  let tc = self.check_header(c.name, c.level_params, expected)
  if c.ty != expected && !tc.is_def_eq(c.ty, expected) {
    let (got, expected) = show_mismatch(c.ty, expected)
    fail("\{c.name} has type\n  \{got}\nexpected\n  \{expected}")
  }
  self.set_const({ ..c, ty: expected, })
}

///|
/// Checks that Eq is the usual equality, which Quot.lift's type (and
/// Quot.sound) rely on.
fn Env::check_eq_for_quot(self : Env) -> Unit raise KernelError {
  guard self.get("Eq") is Some({ kind: Induct(eq), level_params: [u], ty, .. }) &&
    eq.ctors is [refl_name] &&
    self.get(refl_name) is Some({ level_params: [v], ty: refl_ty, .. }) else {
    fail("quotients require the Eq inductive type")
  }
  let prop = sort(Zero)
  // Π {α : Sort u}, α → α → Prop
  if ty !=
    pi(
      "α",
      sort(Param(u)),
      pi("a", bvar(0), pi("b", bvar(1), prop, Default), Default),
      Implicit,
    ) {
    fail("Eq has an unexpected type")
  }
  // Π {α : Sort v} (a : α), @Eq α a a
  let eq_a = mk_apps(cnst("Eq", [Param(v)]), [bvar(1), bvar(0), bvar(0)])
  if refl_ty !=
    pi("α", sort(Param(v)), pi("a", bvar(0), eq_a, Default), Implicit) {
    fail("Eq.refl has an unexpected type")
  }
}

///|
/// The type of a quotient constant over universe parameters lps.
fn quot_type(k : QuotKind, lps : Array[String]) -> Expr {
  let u = Param(lps[0])
  let alpha = fvar("α", sort(u), Implicit)
  let rel = mk_pi(
    [fvar("a", alpha, Default), fvar("b", alpha, Default)],
    sort(Zero),
  )
  let r = fvar(
    "r",
    rel,
    if k is (QuotLift | QuotInd) {
      Implicit
    } else {
      Default
    },
  )
  let quot_r = mk_apps(cnst("Quot", [u]), [alpha, r])
  let a = fvar("a", alpha, Default)
  match k {
    QuotType => mk_pi([alpha, r], sort(u))
    QuotMk => mk_pi([alpha, r, a], quot_r)
    QuotLift => {
      let v = Param(lps[1])
      let beta = fvar("β", sort(v), Implicit)
      let f = fvar("f", mk_pi([fvar("a", alpha, Default)], beta), Default)
      let b = fvar("b", alpha, Default)
      let rab = fvar("h", mk_apps(r, [a, b]), Default)
      let f_eq = mk_apps(cnst("Eq", [v]), [beta, app(f, a), app(f, b)])
      let sound = fvar("h", mk_pi([a, b, rab], f_eq), Default)
      let q = fvar("q", quot_r, Default)
      mk_pi([alpha, r, beta, f, sound, q], beta)
    }
    QuotInd => {
      let beta = fvar(
        "β",
        mk_pi([fvar("q", quot_r, Default)], sort(Zero)),
        Implicit,
      )
      let mk_a = mk_apps(cnst("Quot.mk", [u]), [alpha, r, a])
      let h = fvar("mk", mk_pi([a], app(beta, mk_a)), Default)
      let q = fvar("q", quot_r, Default)
      mk_pi([alpha, r, beta, h, q], app(beta, q))
    }
  }
}

///|
/// Reduces Quot.lift and Quot.ind applied to `Quot.mk r a`.
/// (Lean: quot_reduce_rec.)
fn TypeChecker::reduce_quot(
  self : TypeChecker,
  k : QuotKind,
  args : Array[Expr],
) -> Expr? raise KernelError {
  let mk_pos = match k {
    QuotLift => 5 // Quot.lift α r β f h q
    QuotInd => 4 // Quot.ind α r β h q
    _ => return None
  }
  guard args.get(mk_pos) is Some(q) else { return None }
  let (c, mk_args) = self.whnf(q).app_args()
  guard c.node is Const("Quot.mk", _) && mk_args is [_, _, a] else {
    return None
  }
  Some(mk_apps(app(args[3], a), args[mk_pos + 1:]))
}
