// This file follows Lean's kernel (src/kernel/inductive.cpp): a declaration
// is a group of mutual inductive types sharing their parameters. Nested
// occurrences (like `List Tree` in a constructor of Tree) are first replaced
// by auxiliary types added to the group (see nested.mbt); the group is then
// checked (this file: types, positivity, constructors), its recursors
// generated (recursor.mbt), the nested occurrences restored, and the result
// compared with the exported constants (inductive_claimed.mbt).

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
  claimed~ : Bool = true,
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
    self.set_const(c)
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
    if claimed {
      self.check_claimed_inductive(types, ctors, recs, consts)
    }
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
      rewrite(c.ty, (e, depth) => {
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
    while ty.node is Pi(name=n, ty=dom, body~, info=bi) {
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
  e.any(x => x.node is Const(n, _) && self.names.contains(n))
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
      while ty.node is Pi(ty=dom, body~, ..) {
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
  let is_reflexive = self.any_field(d => d.node is Pi(..) && self.has_ind_occ(d))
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
  while ty.node is Pi(name=n, ty=dom, body~, info=bi) {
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
  if ty.node is Pi(name=n, ty=dom, body~, info=bi) {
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
      while ty.node is Pi(name=n, ty=dom, body~, info=bi) {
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
      while ty.node is Pi(body~, ..) {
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
