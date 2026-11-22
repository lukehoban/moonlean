// This file follows Lean's kernel (src/kernel/inductive.cpp): a declaration
// is a group of mutual inductive types sharing their parameters. Nested
// occurrences (like `List Tree` in a constructor of Tree) are first replaced
// by auxiliary types added to the group (see nested.mbt); the group is then
// checked, its recursors generated, and the nested occurrences restored.

///|
/// An inductive type to be checked, with its constructors.
priv struct IndType {
  name : String
  ty : Expr
  mut ctors : Array[CtorDecl]
}

///|
priv struct CtorDecl {
  name : String
  ty : Expr
}

///|
/// A group of mutual inductive types with common universe parameters and
/// parameters.
priv struct MutualDecl {
  lparams : Array[String]
  nparams : Int32
  types : Array[IndType]
}

///|
fn MutualDecl::names(self : MutualDecl) -> Array[String] {
  self.types.map(t => t.name)
}

///|
/// Checks an inductive declaration, generates the recursors, and checks that
/// the exporter's declaration agrees with them.
fn Env::add_inductive(
  self : Env,
  types : Array[ConstantInfo],
  ctors : Array[ConstantInfo],
  recs : Array[ConstantInfo],
) -> Unit raise KernelError {
  let decl = mutual_decl_of(types, ctors)
  check_distinct(decl.lparams)
  for t in decl.types {
    check_no_nested_aux(t.name, t.ty)
    for c in t.ctors {
      check_no_nested_aux(c.name, c.ty)
    }
  }
  check_uniform_ind_occs(decl)
  let nested = self.elim_nested(decl)
  let added = [] // on failure, remove anything this declaration added
  let add = (c : ConstantInfo) => {
    self.check_fresh(c.name)
    self.consts[c.name] = c
    added.push(c.name)
  }
  try {
    let ic = InductiveChecker::new(self, nested.decl, nested.aux.length(), add)
    let mut consts = ic.run()
    if nested.aux.length() > 0 {
      // The auxiliary types only exist while checking: replace everything by
      // the restored constants.
      consts = nested.restore(decl, consts)
      for n in added {
        self.remove(n)
      }
      added.clear()
      for c in consts {
        add(c)
      }
      nested.check(decl, consts)
    }
    self.check_claimed_inductive(types, ctors, recs, consts)
  } catch {
    KernelError(msg) => {
      for n in added {
        self.remove(n)
      }
      raise KernelError(msg)
    }
  }
}

///|
/// Checks the shape of the exported declaration and collects the
/// constructors of each type.
fn mutual_decl_of(
  types : Array[ConstantInfo],
  ctors : Array[ConstantInfo],
) -> MutualDecl raise KernelError {
  guard types is [t0, ..] && t0.kind is Induct(iv0) else {
    fail("empty inductive declaration")
  }
  let by_name : @hashmap.HashMap[String, ConstantInfo] = @hashmap.HashMap([])
  for c in ctors {
    if by_name.contains(c.name) {
      fail("duplicate constructor name \{c.name}")
    }
    by_name[c.name] = c
  }
  let decl = { lparams: t0.level_params, nparams: iv0.num_params, types: [], }
  let mut n = 0
  for t in types {
    guard t.kind is Induct(iv) &&
      t.level_params == decl.lparams &&
      iv.num_params == decl.nparams else {
      fail("inductive types \{t0.name} and \{t.name} have different parameters")
    }
    let it = { name: t.name, ty: t.ty, ctors: [], }
    for i, cn in iv.ctors {
      guard by_name.get(cn) is Some(c) &&
        c.kind is Ctor(cv) &&
        cv.idx == i &&
        cv.induct == t.name &&
        cv.num_params == iv.num_params &&
        c.level_params == t.level_params else {
        fail("malformed constructor \{cn}")
      }
      it.ctors.push({ name: c.name, ty: c.ty, })
      n += 1
    }
    decl.types.push(it)
  }
  if n != ctors.length() {
    fail("constructor list mismatch")
  }
  decl
}

///|
/// Checks that every occurrence of a type being declared in a constructor
/// type is applied to the declaration's universe levels and parameters (the
/// bound variables of the leading binders). Later phases look at constructor
/// types modulo whnf, which could erase a non-uniform occurrence.
/// (Lean: check_uniform_ind_occs.)
fn check_uniform_ind_occs(d : MutualDecl) -> Unit raise KernelError {
  let lvls = param_levels(d.lparams)
  let names = d.names()
  let np = d.nparams
  for t in d.types {
    for c in t.ctors {
      rewrite_raise(c.ty, (e, depth) => {
        let (f, args) = e.app_args()
        guard f.node is Const(fname, ls) && names.contains(fname) else {
          return None
        }
        // Over-applied: descend, so that the indices are checked too.
        if args.length() > np {
          return None
        }
        let ok = args.length() == np &&
          depth >= np &&
          levels_equiv(ls, lvls) &&
          args
          .iter()
          .mapi((i, a) => a.node is BVar(b) && b == depth - 1 - i)
          .all(x => x)
        if !ok {
          fail(
            "invalid occurrence of \{fname} in \{c.name}: it must be applied to the parameters and universe levels of the declaration",
          )
        }
        Some(e)
      })
      |> ignore
    }
  }
}

///|
/// The type of a free variable.
fn fvar_type(e : Expr) -> Expr {
  guard e.node is FVar(_, ty, _) else { abort("fvar_type: not an fvar") }
  ty
}

///|
fn fvar_name(e : Expr) -> String {
  guard e.node is FVar(n, _, _) else { abort("fvar_name: not an fvar") }
  n
}

///|
/// Checking a mutual declaration (Lean: add_inductive_fn).
priv struct InductiveChecker {
  env : Env
  tc : TypeChecker
  decl : MutualDecl
  names : Array[String]
  num_nested : Int32
  add : (ConstantInfo) -> Unit raise KernelError
  levels : Array[Level] // the universe parameters as levels
  params : Array[Expr]
  ind_consts : Array[Expr] // each type applied to levels
  nindices : Array[Int32]
  mut result_level : Level // every type lives in Sort result_level
  mut elim_level : Level
  mut k_target : Bool
  rec_infos : Array[RecInfo]
}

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
fn InductiveChecker::new(
  env : Env,
  decl : MutualDecl,
  num_nested : Int32,
  add : (ConstantInfo) -> Unit raise KernelError,
) -> InductiveChecker {
  {
    env,
    tc: TypeChecker::new(env, decl.lparams),
    decl,
    names: decl.names(),
    num_nested,
    add,
    levels: param_levels(decl.lparams),
    params: [],
    ind_consts: [],
    nindices: [],
    result_level: Zero,
    elim_level: Zero,
    k_target: false,
    rec_infos: [],
  }
}

///|
/// Checks the declaration and adds its types, constructors and recursors,
/// which it also returns (in that order).
fn InductiveChecker::run(
  self : InductiveChecker,
) -> Array[ConstantInfo] raise KernelError {
  self.check_inductive_types()
  let consts = self.declare_inductive_types()
  self.check_constructors()
  consts.append(self.declare_constructors())
  self.init_elim_level()
  self.init_k_target()
  self.mk_rec_infos()
  consts.append(self.declare_recursors())
  self.check_recursors()
  consts
}

///|
/// Checks each type `Π (params) (indices), Sort u`: all types must have the
/// same parameters and live in the same universe.
fn InductiveChecker::check_inductive_types(
  self : InductiveChecker,
) -> Unit raise KernelError {
  let tc = self.tc
  let np = self.decl.nparams
  for idx, t in self.decl.types {
    self.env.check_fresh(t.name)
    self.env.check_fresh(t.name + ".rec")
    tc.ensure_sort(tc.infer(t.ty)) |> ignore
    let mut ty = tc.whnf(t.ty)
    let mut i = 0
    let mut nindices = 0
    while ty.node is Pi(n, dom, body, bi) {
      if i < np && idx == 0 {
        let fv = fvar(n, dom, bi)
        self.params.push(fv)
        ty = instantiate(body, fv)
        i += 1
      } else if i < np {
        if !tc.is_def_eq(dom, fvar_type(self.params[i])) {
          fail("parameters of all inductive datatypes must match")
        }
        ty = instantiate(body, self.params[i])
        i += 1
      } else {
        ty = instantiate(body, fvar(n, dom, bi))
        nindices += 1
      }
      ty = tc.whnf(ty)
    }
    if i != np {
      fail("number of parameters mismatch in inductive datatype declaration")
    }
    let l = tc.ensure_sort(ty)
    if idx == 0 {
      self.result_level = l
    } else if !l.equiv(self.result_level) {
      fail("mutually inductive types must live in the same universe")
    }
    self.ind_consts.push(cnst(t.name, self.levels))
    self.nindices.push(nindices)
  }
}

///|
/// Whether a type being declared occurs in e.
fn InductiveChecker::has_ind_occ(self : InductiveChecker, e : Expr) -> Bool {
  find_expr(e, x => x.node is Const(n, _) && self.names.contains(n))
}

///|
/// Whether some constructor field satisfies pred (looking at the
/// constructor types syntactically).
fn InductiveChecker::any_field(
  self : InductiveChecker,
  pred : (Expr) -> Bool,
) -> Bool {
  for t in self.decl.types {
    for c in t.ctors {
      let mut ty = c.ty
      while ty.node is Pi(_, dom, body, _) {
        if pred(dom) {
          return true
        }
        ty = body
      }
    }
  }
  false
}

///|
fn InductiveChecker::declare_inductive_types(
  self : InductiveChecker,
) -> Array[ConstantInfo] raise KernelError {
  // Recursive: a type being declared occurs in a constructor field.
  // Reflexive: such a field is a function.
  let is_rec = self.any_field(d => self.has_ind_occ(d))
  let is_reflexive = self.any_field(d => {
    d.node is Pi(_, _, _, _) && self.has_ind_occ(d)
  })
  self.decl.types.mapi((i, t) => {
    let c = {
      name: t.name,
      level_params: self.decl.lparams,
      ty: t.ty,
      kind: Induct({
        num_params: self.decl.nparams,
        num_indices: self.nindices[i],
        all: self.names,
        ctors: t.ctors.map(c => c.name),
        num_nested: self.num_nested,
        is_rec,
        is_reflexive,
      }),
    }
    (self.add)(c)
    c
  })
}

///|
/// Whether e is `I params indices` for the type I at index i, with the
/// indices not mentioning any type being declared.
fn InductiveChecker::is_valid_ind_app_at(
  self : InductiveChecker,
  e : Expr,
  i : Int32,
) -> Bool {
  let (f, args) = e.app_args()
  let np = self.decl.nparams
  f == self.ind_consts[i] &&
  args.length() == np + self.nindices[i] &&
  args[:np] == self.params[:] &&
  !args[np:].iter().any(a => self.has_ind_occ(a))
}

///|
/// The index of the type e is a valid application of, or -1.
fn InductiveChecker::is_valid_ind_app(
  self : InductiveChecker,
  e : Expr,
) -> Int32 {
  for i in 0..<self.decl.types.length() {
    if self.is_valid_ind_app_at(e, i) {
      return i
    }
  }
  -1
}

///|
/// The index of the type J if ty is `Π xs, J params ks` for a type J being
/// declared, or -1.
fn InductiveChecker::is_rec_argument(
  self : InductiveChecker,
  ty : Expr,
) -> Int32 raise KernelError {
  let tc = self.tc
  let mut ty = tc.whnf(ty)
  while ty.node is Pi(n, dom, body, bi) {
    ty = tc.whnf(instantiate(body, fvar(n, dom, bi)))
  }
  self.is_valid_ind_app(ty)
}

///|
/// Checks that the types being declared occur only strictly positively in
/// the type of field #i of constructor ctor.
fn InductiveChecker::check_positivity(
  self : InductiveChecker,
  ty : Expr,
  ctor : String,
  i : Int32,
) -> Unit raise KernelError {
  let ty = self.tc.whnf(ty)
  if !self.has_ind_occ(ty) {
    return
  }
  if ty.node is Pi(n, dom, body, bi) {
    if self.has_ind_occ(dom) {
      fail(
        "arg #\{i + 1} of \{ctor} has a non positive occurrence of the datatypes being declared",
      )
    }
    self.check_positivity(instantiate(body, fvar(n, dom, bi)), ctor, i)
    return
  }
  if self.is_valid_ind_app(ty) < 0 {
    fail(
      "arg #\{i + 1} of \{ctor} contains a non valid occurrence of the datatypes being declared",
    )
  }
}

///|
/// Checks that each constructor is well typed, takes the declaration's
/// parameters, has fields in acceptable universes that mention the types only
/// positively, and returns its type.
fn InductiveChecker::check_constructors(
  self : InductiveChecker,
) -> Unit raise KernelError {
  let tc = self.tc
  let zero_result = self.result_level.simplify() is Zero
  for idx, t in self.decl.types {
    for c in t.ctors {
      self.env.check_fresh(c.name)
      tc.ensure_sort(tc.infer(c.ty)) |> ignore
      let mut ty = c.ty
      let mut i = 0
      while ty.node is Pi(n, dom, body, bi) {
        if i < self.decl.nparams {
          if !tc.is_def_eq(dom, fvar_type(self.params[i])) {
            fail(
              "arg #\{i + 1} of \{c.name} does not match the inductive datatype's parameters",
            )
          }
          ty = instantiate(body, self.params[i])
        } else {
          let l = tc.ensure_sort(tc.infer(dom))
          if !(l.leq(self.result_level) || zero_result) {
            fail(
              "universe level of type_of(arg #\{i + 1}) of \{c.name} is too big for the corresponding inductive datatype",
            )
          }
          self.check_positivity(dom, c.name, i)
          ty = instantiate(body, fvar(n, dom, bi))
        }
        i += 1
      }
      if !self.is_valid_ind_app_at(ty, idx) {
        fail("invalid return type for \{c.name}")
      }
    }
  }
}

///|
fn InductiveChecker::declare_constructors(
  self : InductiveChecker,
) -> Array[ConstantInfo] raise KernelError {
  let cs = []
  for t in self.decl.types {
    for i, c in t.ctors {
      let mut arity = 0
      let mut ty = c.ty
      while ty.node is Pi(_, _, body, _) {
        arity += 1
        ty = body
      }
      let ci = {
        name: c.name,
        level_params: self.decl.lparams,
        ty: c.ty,
        kind: Ctor({
          induct: t.name,
          idx: i,
          num_params: self.decl.nparams,
          num_fields: arity - self.decl.nparams,
        }),
      }
      (self.add)(ci)
      cs.push(ci)
    }
  }
  cs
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
  while ty.node is Pi(n, dom, body, bi) {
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
  while ty.node is Pi(_, _, body, _) {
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
  while ty.node is Pi(n, dom, body, bi) {
    let fv = fvar(n, dom, bi)
    fields.push(fv)
    if self.is_rec_argument(dom) >= 0 {
      let xs = []
      let mut fty = tc.whnf(dom)
      while fty.node is Pi(xn, xdom, xbody, xbi) {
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
    while ty.node is Pi(n, dom, body, bi) {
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
    guard self.env.get(name) is Some(rec_info) else { panic() }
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

///|
/// Compares the exported declaration with the checked constants (types,
/// constructors and recursors, as returned by run/restore).
fn Env::check_claimed_inductive(
  self : Env,
  types : Array[ConstantInfo],
  ctors : Array[ConstantInfo],
  recs : Array[ConstantInfo],
  consts : Array[ConstantInfo],
) -> Unit raise KernelError {
  let by_name : @hashmap.HashMap[String, ConstantInfo] = @hashmap.HashMap([])
  let mut nrecs = 0
  for c in consts {
    by_name[c.name] = c
    if c.kind is Rec(_) {
      nrecs += 1
    }
  }
  for t in types {
    guard t.kind is Induct(tv) &&
      by_name.get(t.name) is Some({ kind: Induct(i), .. }) &&
      tv.num_indices == i.num_indices &&
      tv.num_nested == i.num_nested &&
      tv.is_rec == i.is_rec &&
      tv.is_reflexive == i.is_reflexive else {
      fail("\{t.name}: numIndices/numNested/isRec/isReflexive do not match")
    }
  }
  for c in ctors {
    guard c.kind is Ctor(cv) &&
      by_name.get(c.name) is Some({ kind: Ctor(ci), ty, .. }) else {
      panic()
    }
    if cv.num_fields != ci.num_fields {
      fail(
        "constructor \{c.name} has \{ci.num_fields} fields, expected \{cv.num_fields}",
      )
    }
    if c.ty != ty && !TypeChecker::new(self, c.level_params).is_def_eq(c.ty, ty) {
      fail("constructor \{c.name} does not match its restored type")
    }
  }
  if recs.length() != nrecs {
    fail("expected \{nrecs} recursors, got \{recs.length()}")
  }
  let seen : @hashset.HashSet[String] = @hashset.HashSet([])
  for claimed in recs {
    guard by_name.get(claimed.name) is Some({ kind: Rec(_), .. } as rec) else {
      fail("unexpected recursor \{claimed.name}")
    }
    if seen.contains(claimed.name) {
      fail("duplicate recursor \{claimed.name}")
    }
    seen.add(claimed.name)
    self.check_claimed_recursor(rec, claimed)
  }
}

///|
/// Compares the exporter's recursor to the generated one.
fn Env::check_claimed_recursor(
  self : Env,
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
  let tc = TypeChecker::new(self, rec.level_params)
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
