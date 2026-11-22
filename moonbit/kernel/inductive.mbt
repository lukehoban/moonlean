///|
/// Checks an inductive type and its constructors, generates the recursor, and
/// checks that the exporter's recursor agrees with it.
///
/// Only single (non-mutual), non-nested inductive types are supported so far.
fn Env::add_inductive(
  self : Env,
  types : Array[ConstantInfo],
  ctors : Array[ConstantInfo],
  recs : Array[ConstantInfo],
) -> Unit raise KernelError {
  guard types is [ind] && recs is [claimed] && ind.kind is Induct(iv) else {
    fail("mutual inductive types are not supported yet")
  }
  if iv.num_nested != 0 {
    fail("nested inductive types are not supported yet")
  }
  self.check_fresh(ind.name)
  check_distinct(ind.level_params)
  let added = [] // on failure, remove anything this declaration added
  let add = (c : ConstantInfo) => {
    self.check_fresh(c.name)
    self.consts[c.name] = c
    added.push(c.name)
  }
  try {
    let ic = InductiveChecker::new(self, ind, iv)
    ic.check_type()
    add(ind)
    if ctors.length() != iv.ctors.length() {
      fail("constructor list mismatch")
    }
    for i, c in ctors {
      guard c.kind is Ctor(cv) &&
        c.name == iv.ctors[i] &&
        cv.idx == i &&
        cv.induct == ind.name &&
        cv.num_params == iv.num_params &&
        c.level_params == ind.level_params else {
        fail("malformed constructor \{c.name}")
      }
      ic.check_ctor(c, cv)
      add(c)
    }
    if ic.is_rec != iv.is_rec || ic.is_reflexive != iv.is_reflexive {
      fail("isRec/isReflexive flags do not match")
    }
    let rec = ic.mk_recursor(claimed)
    add(rec)
    ic.check_claimed_recursor(rec, claimed)
  } catch {
    KernelError(msg) => {
      for n in added {
        self.consts.remove(n)
      }
      raise KernelError(msg)
    }
  }
}

///|
priv struct InductiveChecker {
  env : Env
  tc : TypeChecker
  ind : ConstantInfo
  iv : InductVal
  params : Array[Expr]
  mut result_level : Level // the inductive lives in Sort result_level
  ctors : Array[CtorData]
  mut is_rec : Bool
  mut is_reflexive : Bool
}

///|
priv struct CtorData {
  name : String
  fields : Array[Expr]
  field_levels : Array[Level]
  result_indices : Array[Expr]
}

///|
fn InductiveChecker::new(
  env : Env,
  ind : ConstantInfo,
  iv : InductVal,
) -> InductiveChecker {
  {
    env,
    tc: TypeChecker::new(env, ind.level_params),
    ind,
    iv,
    params: [],
    result_level: Zero,
    ctors: [],
    is_rec: false,
    is_reflexive: false,
  }
}

///|
/// Checks `Π (params) (indices), Sort u` and records the params and u.
fn InductiveChecker::check_type(
  self : InductiveChecker,
) -> Unit raise KernelError {
  let tc = self.tc
  tc.ensure_sort(tc.infer(self.ind.ty)) |> ignore
  let mut ty = self.ind.ty
  for i in 0..<(self.iv.num_params + self.iv.num_indices) {
    guard tc.whnf(ty).node is Pi(n, dom, body, bi) else {
      fail("type of \{self.ind.name} has fewer binders than params + indices")
    }
    let fv = fvar(n, dom, bi)
    if i < self.iv.num_params {
      self.params.push(fv)
    }
    ty = instantiate(body, fv)
  }
  guard tc.whnf(ty).node is Sort(l) else {
    fail("type of \{self.ind.name} does not end in a Sort")
  }
  self.result_level = l
}

///|
/// Whether e is `I params indices` with I's own universe parameters, exactly
/// the inductive's parameters, and indices not mentioning I.
fn InductiveChecker::is_valid_ind_app(
  self : InductiveChecker,
  e : Expr,
) -> Bool {
  let (c, args) = e.app_args()
  let np = self.iv.num_params
  c.node is Const(n, ls) &&
  n == self.ind.name &&
  ls == param_levels(self.ind.level_params) &&
  args.length() == np + self.iv.num_indices &&
  args[:np] == self.params[:] &&
  !args[np:].iter().any(a => occurs_const(n, a))
}

///|
fn InductiveChecker::check_ctor(
  self : InductiveChecker,
  c : ConstantInfo,
  cv : CtorVal,
) -> Unit raise KernelError {
  let tc = self.tc
  tc.ensure_sort(tc.infer(c.ty)) |> ignore
  let mut ty = c.ty
  for p in self.params {
    guard ty.node is Pi(_, dom, body, _) &&
      p.node is FVar(_, pty, _) &&
      tc.is_def_eq(dom, pty) else {
      fail("constructor \{c.name} parameters do not match the inductive's")
    }
    ty = instantiate(body, p)
  }
  let fields = []
  let field_levels = []
  while ty.node is Pi(n, dom, body, bi) {
    let l = tc.ensure_sort(tc.infer(dom))
    if !(self.result_level.simplify() is Zero || l.leq(self.result_level)) {
      fail(
        "universe level of field \{n} of \{c.name} is too big for the inductive type",
      )
    }
    if self.check_positivity(dom, c.name) {
      self.is_rec = true
      if tc.whnf(dom).node is Pi(_, _, _, _) {
        self.is_reflexive = true
      }
    }
    let fv = fvar(n, dom, bi)
    fields.push(fv)
    field_levels.push(l)
    ty = instantiate(body, fv)
  }
  if fields.length() != cv.num_fields {
    fail(
      "constructor \{c.name} has \{fields.length()} fields, expected \{cv.num_fields}",
    )
  }
  if !self.is_valid_ind_app(ty) {
    fail(
      "constructor \{c.name} must return \{self.ind.name} applied to its parameters",
    )
  }
  let result_indices = ty.app_args().1[self.iv.num_params:].to_owned()
  self.ctors.push({ name: c.name, fields, field_levels, result_indices, })
}

///|
/// Checks that the inductive occurs only strictly positively in a field type,
/// and reports whether the field is recursive.
fn InductiveChecker::check_positivity(
  self : InductiveChecker,
  ty : Expr,
  ctor : String,
) -> Bool raise KernelError {
  let ty = self.tc.whnf(ty)
  let name = self.ind.name
  if !occurs_const(name, ty) {
    return false
  }
  match ty.node {
    Pi(n, dom, body, bi) => {
      if occurs_const(name, dom) {
        fail("\{name} occurs in a non-positive position in constructor \{ctor}")
      }
      self.check_positivity(instantiate(body, fvar(n, dom, bi)), ctor)
    }
    _ if self.is_valid_ind_app(ty) => true
    _ =>
      fail(
        "invalid occurrence of \{name} in constructor \{ctor} (nested inductives are not supported yet)",
      )
  }
}

///|
/// Whether the recursor may only eliminate into Prop. A Prop-valued inductive
/// may eliminate into any universe only if it has at most one constructor and
/// every non-proof field of that constructor appears in the result indices
/// (e.g. Eq, And).
fn InductiveChecker::elim_only_at_universe_zero(
  self : InductiveChecker,
) -> Bool {
  if self.result_level.is_not_zero() {
    return false
  }
  match self.ctors {
    [] => false
    [c] =>
      c.fields
      .iter()
      .zip(c.field_levels.iter())
      .any(p => !(p.1.simplify() is Zero) && !c.result_indices.contains(p.0))
    _ => true
  }
}

///|
/// A recursive field `b : Π xs, I params indices` of a constructor.
priv struct RecField {
  field : Expr
  xs : Array[Expr]
  indices : Array[Expr]
}

///|
/// The recursive occurrence `b xs`.
fn RecField::app(self : RecField) -> Expr {
  mk_apps(self.field, self.xs)
}

///|
fn InductiveChecker::rec_fields(
  self : InductiveChecker,
  c : CtorData,
) -> Array[RecField] raise KernelError {
  let tc = self.tc
  let rs = []
  for f in c.fields {
    guard f.node is FVar(_, fty, _) else { panic() }
    if !self.check_positivity(fty, c.name) {
      continue
    }
    let xs = []
    let mut ty = tc.whnf(fty)
    while ty.node is Pi(n, dom, body, bi) {
      let x = fvar(n, dom, bi)
      xs.push(x)
      ty = tc.whnf(instantiate(body, x))
    }
    let indices = ty.app_args().1[self.iv.num_params:].to_owned()
    rs.push({ field: f, xs, indices, })
  }
  rs
}

///|
/// Builds I.rec:
///
///   I.rec : Π (params) {motive : Π (indices) (t : I params indices), Sort u}
///             (minor_c : Π (fields) (ihs), motive idx_c (c params fields))...
///             (indices) (t : I params indices), motive indices t
///
/// with one rule per constructor c:
///
///   I.rec params motive minors idx_c (c params fields) ~> minor_c fields ihs
///
/// where each ih for a recursive field b is `fun xs => I.rec ... (b xs)`.
fn InductiveChecker::mk_recursor(
  self : InductiveChecker,
  claimed : ConstantInfo,
) -> ConstantInfo raise KernelError {
  let tc = self.tc
  let ind = self.ind
  let rec_name = ind.name + ".rec"
  if claimed.name != rec_name {
    fail("unexpected recursor name \{claimed.name}")
  }

  // The universe the motive eliminates into.
  let (elim_level, rec_lparams) = if self.elim_only_at_universe_zero() {
    (Zero, ind.level_params)
  } else {
    guard claimed.level_params is [u, .. rest] &&
      rest.length() == ind.level_params.length() else {
      fail("recursor \{rec_name} should have an extra universe parameter")
    }
    if ind.level_params.contains(u) {
      fail("recursor universe parameter \{u} clashes with the inductive's")
    }
    (Param(u), [u, ..ind.level_params])
  }
  let params = self.params

  // motive : Π (indices) (t : I params indices), Sort elim_level
  let mut ty = tc.instantiate_pis(ind.ty, params, None)
  let indices = []
  for _ in 0..<self.iv.num_indices {
    guard tc.ensure_pi(ty).node is Pi(n, dom, body, _) else { panic() }
    let fv = fvar(n, dom, Implicit)
    indices.push(fv)
    ty = instantiate(body, fv)
  }
  let ind_levels = param_levels(ind.level_params)
  let ind_app = mk_apps(cnst(ind.name, ind_levels), [..params, ..indices])
  let major = fvar("t", ind_app, Default)
  let motive = fvar(
    "motive",
    mk_pi([..indices, major], sort(elim_level)),
    Implicit,
  )

  // One minor premise per constructor.
  let minors = []
  let rec_fields = []
  for c in self.ctors {
    let rfs = self.rec_fields(c)
    rec_fields.push(rfs)
    let ihs = rfs.map(r => {
      let ih_type = mk_pi(r.xs, mk_apps(motive, [..r.indices, r.app()]))
      guard r.field.node is FVar(n, _, _) else { panic() }
      fvar(n + "_ih", ih_type, Default)
    })
    let ctor_app = mk_apps(cnst(c.name, ind_levels), [..params, ..c.fields])
    let minor_type = mk_pi(
      [..c.fields, ..ihs],
      mk_apps(motive, [..c.result_indices, ctor_app]),
    )
    let minor_name = match c.name.rev_split_once(".") {
      Some((_, last)) => last.to_owned()
      None => c.name
    }
    minors.push(fvar(minor_name, minor_type, Default))
  }

  // prefix = params, motive, minors: the arguments shared by every rule.
  let prefix = [..params, motive, ..minors]
  let rec_type = mk_pi(
    [..prefix, ..indices, major],
    mk_apps(motive, [..indices, major]),
  )
  let rec_const = cnst(rec_name, param_levels(rec_lparams))
  let rules = self.ctors.mapi((i, c) => {
    let ih_vals = rec_fields[i].map(r => {
      mk_lam(r.xs, mk_apps(rec_const, [..prefix, ..r.indices, r.app()]))
    })
    let rhs = mk_lam(
      [..prefix, ..c.fields],
      mk_apps(minors[i], [..c.fields, ..ih_vals]),
    )
    { ctor: c.name, num_fields: c.fields.length(), rhs, }
  })
  let k = self.result_level is Zero && self.ctors is [{ fields: [], .. }]
  {
    name: rec_name,
    level_params: rec_lparams,
    ty: rec_type,
    kind: Rec({
      induct: ind.name,
      num_params: self.iv.num_params,
      num_indices: self.iv.num_indices,
      num_motives: 1,
      num_minors: self.ctors.length(),
      rules,
      k,
    }),
  }
}

///|
/// Compares the exporter's recursor to the generated one.
fn InductiveChecker::check_claimed_recursor(
  self : InductiveChecker,
  rec : ConstantInfo,
  claimed : ConstantInfo,
) -> Unit raise KernelError {
  guard rec.kind is Rec(r) &&
    claimed.kind is Rec(cr) &&
    claimed.level_params == rec.level_params &&
    cr.num_params == r.num_params &&
    cr.num_indices == r.num_indices &&
    cr.num_motives == r.num_motives &&
    cr.num_minors == r.num_minors &&
    cr.k == r.k &&
    cr.rules.length() == r.rules.length() else {
    fail("recursor \{rec.name} does not match the generated recursor")
  }
  let tc = TypeChecker::new(self.env, rec.level_params)
  if !tc.is_def_eq(claimed.ty, rec.ty) {
    fail(
      "recursor \{rec.name} has type\n  \{claimed.ty}\nexpected\n  \{rec.ty}",
    )
  }
  for i, rule in r.rules {
    let c = cr.rules[i]
    if c.ctor != rule.ctor ||
      c.num_fields != rule.num_fields ||
      !tc.is_def_eq(c.rhs, rule.rhs) {
      fail("recursor rule for \{rule.ctor} does not match the generated rule")
    }
  }
}
