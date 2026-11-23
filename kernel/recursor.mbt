// Recursor generation for a checked mutual declaration, following Lean's
// kernel (src/kernel/inductive.cpp): the elimination universe, K-like
// reduction, the recursors' binders (mk_rec_infos), the recursors and their
// rules (declare_recursors), and a defensive check of the result
// (check_recursors).

///|
/// The recursor's binders for one type of the group.
priv struct RecInfo {
  motive : Expr
  minors : Array[Expr]
  indices : Array[Expr]
  major : Expr
  ctors : Array[CtorInfo]
}

///|
/// A constructor opened with fresh free variables for its fields.
priv struct CtorInfo {
  name : String
  fields : Array[Expr]
  rec_fields : Array[RecField]
  result_indices : Array[Expr]
}

///|
/// A recursive field `b : Π xs, J params ks` of a constructor, where J is the
/// type at index type_idx of the group.
priv struct RecField {
  field : Expr
  xs : Array[Expr]
  type_idx : Int32
  indices : Array[Expr]
}

///|
/// The recursive occurrence `b xs`.
fn RecField::app(self : RecField) -> Expr {
  mk_apps(self.field, self.xs)
}

///|
/// Whether the recursors may only eliminate into Prop. An inductive predicate
/// may eliminate into any universe only if it is not mutual, has at most one
/// constructor, and every non-proof field of that constructor appears in the
/// result indices (e.g. Eq, And).
fn InductiveChecker::elim_only_at_universe_zero(
  self : InductiveChecker,
) -> Bool raise KernelError {
  let tc = self.tc
  if self.result_level.is_not_zero() {
    return false
  }
  if self.decl.types.length() > 1 {
    return true
  }
  let ctors = self.decl.types[0].ctors
  if ctors.length() != 1 {
    return ctors.length() > 1
  }
  let mut ty = ctors[0].ty
  let to_check = [] // fields that must occur in the result type
  let mut i = 0
  while ty.node is Pi(name=n, ty=dom, body~, info=bi) {
    let fv = fvar(n, dom, bi)
    if i >= self.decl.nparams &&
      !(tc.ensure_sort(tc.infer(dom)).simplify() is Zero) {
      to_check.push(fv)
    }
    ty = instantiate(body, fv)
    i += 1
  }
  let result_args = ty.app_args().1
  to_check.iter().any(f => !result_args.contains(f))
}

///|
/// Picks the universe the motives eliminate into: Prop, or a fresh universe
/// parameter u (u_1, u_2, ... if u is taken).
fn InductiveChecker::init_elim_level(
  self : InductiveChecker,
) -> Unit raise KernelError {
  if self.elim_only_at_universe_zero() {
    self.elim_level = Zero
    return
  }
  let mut u = "u"
  let mut i = 1
  while self.decl.lparams.contains(u) {
    u = "u_\{i}"
    i += 1
  }
  self.elim_level = Param(u)
}

///|
/// K-like reduction applies to a non-mutual inductive predicate with one
/// constructor that has no fields (e.g. Eq).
fn InductiveChecker::init_k_target(self : InductiveChecker) -> Unit {
  let types = self.decl.types
  self.k_target = false
  guard types is [t] && t.ctors is [c] && self.result_level.simplify() is Zero else {
    return
  }
  let mut n = 0
  let mut ty = c.ty
  while ty.node is Pi(body~, ..) {
    n += 1
    ty = body
  }
  self.k_target = n == self.decl.nparams
}

///|
/// Splits a valid `J params indices` into J's index and indices.
fn InductiveChecker::ind_indices(
  self : InductiveChecker,
  e : Expr,
) -> (Int32, Array[Expr]) raise KernelError {
  let i = self.is_valid_ind_app(e)
  if i < 0 {
    fail("unexpected occurrence of an inductive type: \{e}")
  }
  (i, e.app_args().1[self.decl.nparams:].to_owned())
}

///|
/// Opens constructor c's fields and finds its recursive fields.
fn InductiveChecker::open_ctor(
  self : InductiveChecker,
  c : CtorDecl,
) -> (CtorInfo, Int32) raise KernelError {
  let tc = self.tc
  let fields = []
  let rec_fields = []
  let mut ty = tc.instantiate_pis(c.ty, self.params, None)
  while ty.node is Pi(name=n, ty=dom, body~, info=bi) {
    let fv = fvar(n, dom, bi)
    fields.push(fv)
    if self.is_rec_argument(dom) >= 0 {
      let xs = []
      let mut fty = tc.whnf(dom)
      while fty.node is Pi(name=xn, ty=xdom, body=xbody, info=xbi) {
        let x = fvar(xn, xdom, xbi)
        xs.push(x)
        fty = tc.whnf(instantiate(xbody, x))
      }
      let (type_idx, indices) = self.ind_indices(fty)
      rec_fields.push({ field: fv, xs, type_idx, indices, })
    }
    ty = instantiate(body, fv)
  }
  let (idx, result_indices) = self.ind_indices(ty)
  ({ name: c.name, fields, rec_fields, result_indices, }, idx)
}

///|
/// Builds, for each type of the group, the motive, the indices and major
/// premise, and one minor premise per constructor:
///
///   motive_I : Π (indices) (t : I params indices), Sort elim_level
///   minor_c  : Π (fields) (ihs), motive_I idx_c (c params fields)
///
/// where each ih for a recursive field `b : Π xs, J params ks` has type
/// `Π xs, motive_J ks (b xs)`.
fn InductiveChecker::mk_rec_infos(
  self : InductiveChecker,
) -> Unit raise KernelError {
  let tc = self.tc
  let params = self.params
  let mutual = self.decl.types.length() > 1
  for i, t in self.decl.types {
    let indices = []
    let mut ty = tc.whnf(tc.instantiate_pis(t.ty, params, None))
    while ty.node is Pi(name=n, ty=dom, body~, info=bi) {
      let fv = fvar(n, dom, bi)
      indices.push(fv)
      ty = tc.whnf(instantiate(body, fv))
    }
    let major = fvar(
      "t",
      mk_apps(self.ind_consts[i], [..params, ..indices]),
      Default,
    )
    let motive_name = if mutual { "motive_\{i + 1}" } else { "motive" }
    let motive = fvar(
      motive_name,
      mk_pi([..indices, major], sort(self.elim_level)),
      Implicit,
    )
    self.rec_infos.push({ motive, minors: [], indices, major, ctors: [], })
  }
  for i, t in self.decl.types {
    for c in t.ctors {
      let (ci, idx) = self.open_ctor(c)
      let ihs = ci.rec_fields.map(r => {
        let ih_type = mk_pi(
          r.xs,
          mk_apps(self.rec_infos[r.type_idx].motive, [..r.indices, r.app()]),
        )
        fvar(fvar_name(r.field) + "_ih", ih_type, Default)
      })
      let ctor_app = mk_apps(cnst(c.name, self.levels), [..params, ..ci.fields])
      let minor_type = mk_pi(
        [..ci.fields, ..ihs],
        mk_apps(self.rec_infos[idx].motive, [..ci.result_indices, ctor_app]),
      )
      let minor_name = match c.name.strip_prefix(t.name + ".") {
        Some(rest) => rest.to_owned()
        None => c.name
      }
      self.rec_infos[i].minors.push(fvar(minor_name, minor_type, Default))
      self.rec_infos[i].ctors.push(ci)
    }
  }
}

///|
fn InductiveChecker::rec_level_params(self : InductiveChecker) -> Array[String] {
  match self.elim_level {
    Param(u) => [u, ..self.decl.lparams]
    _ => self.decl.lparams
  }
}

///|
/// All motives and all minor premises of the group.
fn InductiveChecker::motives_and_minors(
  self : InductiveChecker,
) -> (Array[Expr], Array[Expr]) {
  let motives = []
  let minors = []
  for info in self.rec_infos {
    motives.push(info.motive)
    minors.append(info.minors)
  }
  (motives, minors)
}

///|
/// Adds one recursor per type I of the group:
///
///   I.rec : Π (params) (motives) (minors) (indices) (t : I params indices),
///             motive_I indices t
///
/// with one rule per constructor c of I:
///
///   I.rec params motives minors idx_c (c params fields) ~> minor_c fields ihs
///
/// where each ih for a recursive field b is
/// `fun xs => J.rec params motives minors ks (b xs)`.
fn InductiveChecker::declare_recursors(
  self : InductiveChecker,
) -> Array[ConstantInfo] raise KernelError {
  let (motives, minors) = self.motives_and_minors()
  let prefix = [..self.params, ..motives, ..minors] // shared by every rule
  let rec_lparams = self.rec_level_params()
  let rec_levels = param_levels(rec_lparams)
  let cs = []
  let mut minor_idx = 0
  for i, info in self.rec_infos {
    let rec_type = mk_pi(
      [..prefix, ..info.indices, info.major],
      mk_apps(info.motive, [..info.indices, info.major]),
    )
    let rules = []
    for c in info.ctors {
      let ihs = c.rec_fields.map(r => {
        let rec = cnst(self.decl.types[r.type_idx].name + ".rec", rec_levels)
        mk_lam(r.xs, mk_apps(rec, [..prefix, ..r.indices, r.app()]))
      })
      let rhs = mk_lam(
        [..prefix, ..c.fields],
        mk_apps(minors[minor_idx], [..c.fields, ..ihs]),
      )
      rules.push({ ctor: c.name, num_fields: c.fields.length(), rhs, })
      minor_idx += 1
    }
    let t = self.decl.types[i]
    let rec = {
      name: t.name + ".rec",
      level_params: rec_lparams,
      ty: rec_type,
      kind: Rec({
        induct: t.name,
        num_params: self.decl.nparams,
        num_indices: self.nindices[i],
        num_motives: motives.length(),
        num_minors: minors.length(),
        rules,
        k: self.k_target,
      }),
    }
    (self.add)(rec)
    cs.push(rec)
  }
  cs
}

///|
/// Defensively checks the generated recursors: their types are well typed
/// and each rule is type preserving (the recursor applied to a constructor
/// has the same type as its reduct). (Lean: check_recursors.)
fn InductiveChecker::check_recursors(
  self : InductiveChecker,
) -> Unit raise KernelError {
  let lps = self.rec_level_params()
  let tc = TypeChecker::new(self.env, lps)
  let (motives, minors) = self.motives_and_minors()
  for i, info in self.rec_infos {
    let name = self.decl.types[i].name + ".rec"
    guard self.env.get(name) is Some(rec_info) else {
      abort("invariant: recursor \{name} was declared")
    }
    tc.ensure_sort(tc.infer(rec_info.ty)) |> ignore
    let pre = mk_apps(
      cnst(name, param_levels(lps)),
      [..self.params, ..motives, ..minors],
    )
    for c in info.ctors {
      let ctor_app = mk_apps(
        cnst(c.name, self.levels),
        [..self.params, ..c.fields],
      )
      let lhs = mk_apps(pre, [..c.result_indices, ctor_app])
      if !tc.is_def_eq(tc.infer(tc.whnf(lhs)), tc.infer(lhs)) {
        fail(
          "generated recursor computation rule for \{c.name} is not type-preserving",
        )
      }
    }
  }
}
