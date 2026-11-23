// Nested inductive types (Lean: elim_nested_inductive_fn and restore_nested
// in src/kernel/inductive.cpp).
//
// A nested occurrence is an application `I Ds is` of a previously declared
// inductive I whose parameters Ds mention a type being declared, as in
//
//   inductive Tree | node : List Tree → Tree
//
// Each distinct `I Ds` is replaced by an auxiliary type `Iaux As` (As being
// the declaration's parameters) whose constructors are copies of I's with Ds
// substituted for I's parameters, and the same is done for the types mutual
// with I. The result is an ordinary mutual declaration:
//
//   mutual
//     inductive Tree | node : _nested.List_1 → Tree
//     inductive _nested.List_1
//       | nil : _nested.List_1
//       | cons : Tree → _nested.List_1 → _nested.List_1
//   end
//
// which is checked as usual. Its constructors and recursors are then
// translated back (`_nested.List_1` ~> `List Tree`), and the recursors of the
// auxiliary types are renamed after the first type: Tree.rec_1, Tree.rec_2, ...

///|
let nested_prefix = "_nested"

///|
/// Rejects declarations referring to auxiliary types, which only exist while
/// checking a nested declaration.
fn check_no_nested_aux(n : String, e : Expr) -> Unit raise KernelError {
  let is_aux = (n : String) => {
    n == nested_prefix || n.has_prefix(nested_prefix + ".")
  }
  if e.any(x => {
      match x.node {
        Const(c, _) => is_aux(c)
        Proj(s, _, _) => is_aux(s)
        _ => false
      }
    }) {
    fail(
      "invalid declaration \{n}, it uses the reserved prefix \{nested_prefix}",
    )
  }
}

///|
/// The auxiliary type aux stands for nested, an application `I Ds` whose free
/// variables are the parameters of the NestedElim.
priv struct NestedAux {
  nested : Expr
  aux : String
}

///|
/// A constructor of the auxiliary type ty, copied from orig.
priv struct AuxCtor {
  ty : String
  orig : String
}

///|
priv struct NestedElim {
  env : Env
  decl : MutualDecl // the original types followed by the auxiliary ones
  levels : Array[Level]
  mut params : Array[Expr]
  aux : Array[NestedAux]
  aux_ctors : @hashmap.HashMap[String, AuxCtor]
  mut next_idx : Int32
}

///|
/// The declaration with nested occurrences replaced by auxiliary types.
/// Without nested occurrences, the declaration is unchanged.
fn Env::elim_nested(self : Env, d : MutualDecl) -> NestedElim raise KernelError {
  let n : NestedElim = {
    env: self,
    decl: {
      lparams: d.lparams,
      nparams: d.nparams,
      types: d.types.map(t => { ..t, }),
    },
    levels: param_levels(d.lparams),
    params: [],
    aux: [],
    aux_ctors: @hashmap.HashMap([]),
    next_idx: 1,
  }
  n.params = n.open_params(d.types[0].ty).0
  // The loop also processes the auxiliary types it appends.
  let mut i = 0
  while i < n.decl.types.length() {
    let t = n.decl.types[i]
    t.ctors = t.ctors.map(c => {
      // Fresh parameters for each constructor keep its binder names and infos.
      let (as_, body) = n.open_params(c.ty)
      let body = rewrite(body, (e, _) => n.replace_if_nested(as_, e))
      { name: c.name, ty: mk_pi(as_, body), }
    })
    i += 1
  }
  n
}

///|
/// Instantiates the declaration's parameters in ty with new free variables.
fn NestedElim::open_params(
  self : NestedElim,
  ty : Expr,
) -> (Array[Expr], Expr) raise KernelError {
  let as_ = []
  let mut ty = ty
  for _ in 0..<self.decl.nparams {
    guard ty.node is Pi(name=n, ty=dom, body~, info=bi) else {
      fail(
        "invalid inductive datatype declaration, incorrect number of parameters",
      )
    }
    let fv = fvar(n, dom, bi)
    as_.push(fv)
    ty = instantiate(body, fv)
  }
  (as_, ty)
}

///|
/// Replaces the free variables as_ by the declaration's params.
fn NestedElim::replace_params(
  self : NestedElim,
  e : Expr,
  as_ : Array[Expr],
) -> Expr {
  instantiate_rev(abstract_fvars(e, as_), self.params)
}

///|
/// I's info if e is a nested occurrence `I Ds is`.
fn NestedElim::nested_inductive(
  self : NestedElim,
  e : Expr,
) -> (ConstantInfo, InductVal)? raise KernelError {
  guard e.node is App(_, _) else { return None }
  let (f, args) = e.app_args()
  guard f.node is Const(fname, ls) &&
    self.env.get(fname) is Some({ kind: Induct(iv), .. } as info) &&
    iv.num_params <= args.length() else {
    return None
  }
  if ls.length() != info.level_params.length() {
    fail(
      "invalid nested inductive datatype \{fname}, incorrect number of universe levels",
    )
  }
  let names = self.decl.names()
  let ds = args[:iv.num_params]
  if !ds.iter().any(a => a.any(x => x.node is Const(c, _) && names.contains(c))) {
    return None
  }
  if ds.iter().any(a => a.bvar_range > 0) {
    fail(
      "invalid nested inductive datatype \{fname}, nested inductive datatypes parameters cannot contain local variables",
    )
  }
  Some((info, iv))
}

///|
/// Strips the first args.length() binders of the Pi e and substitutes args
/// for them.
fn instantiate_params(
  e : Expr,
  args : ArrayView[Expr],
) -> Expr raise KernelError {
  let mut e = e
  for _ in 0..<args.length() {
    guard e.node is Pi(body~, ..) else {
      fail("invalid nested inductive datatype, ill-formed declaration")
    }
    e = body
  }
  instantiate_rev(e, args)
}

///|
/// Replaces the leading name components p of n by r.
fn replace_prefix(n : String, p : String, r : String) -> String {
  if n == p {
    return r
  }
  match n.strip_prefix(p + ".") {
    Some(rest) => r + "." + rest.to_owned()
    None => n
  }
}

///|
fn NestedElim::unique_name(self : NestedElim, base : String) -> String {
  for ;; {
    let r = "\{base}_\{self.next_idx}"
    self.next_idx += 1
    if self.env.get(r) is None {
      return r
    }
  }
}

///|
/// Replaces a nested occurrence `I Ds is` by `Iaux as is`, creating Iaux (and
/// auxiliary copies of the types mutual with I) if needed.
fn NestedElim::replace_if_nested(
  self : NestedElim,
  as_ : Array[Expr],
  e : Expr,
) -> Expr? raise KernelError {
  guard self.nested_inductive(e) is Some((_, iv)) else { return None }
  let (f, args) = e.app_args()
  guard f.node is Const(fname, ls) else {
    abort("invariant: a nested occurrence is headed by a constant")
  }
  let ds = args[:iv.num_params]
  let indices = args[iv.num_params:]
  let aux_app = (aux : String) => {
    mk_apps(mk_apps(cnst(aux, self.levels), as_), indices)
  }
  let key = self.replace_params(mk_apps(f, ds), as_)
  for a in self.aux {
    if a.nested == key {
      return Some(aux_app(a.aux))
    }
  }
  let mut result = None
  for j_name in iv.all {
    guard self.env.get(j_name) is Some({ kind: Induct(jv), .. } as j) else {
      fail("unknown inductive type \{j_name}")
    }
    let aux_name = self.unique_name(nested_prefix + "." + j_name)
    let jds = mk_apps(cnst(j_name, ls), ds)
    self.aux.push({ nested: self.replace_params(jds, as_), aux: aux_name, })
    if j_name == fname {
      result = Some(aux_app(aux_name))
    }
    // The constructor types still mention J; they are replaced when the main
    // loop reaches the new type.
    let copy_type = (c : ConstantInfo) => {
      let t = instantiate_lparams(c.ty, c.level_params, ls)
      mk_pi(as_, instantiate_params(t, ds))
    }
    let ctors = []
    for c_name in jv.ctors {
      guard self.env.get(c_name) is Some(c) else {
        abort(
          "invariant: constructor \{c_name} of \{j_name} is in the environment",
        )
      }
      // A constructor not named J.c keeps its name (as in Lean), and then
      // clashes with the existing constructor when declared.
      let aux_c = replace_prefix(c_name, j_name, aux_name)
      self.aux_ctors[aux_c] = { ty: aux_name, orig: c_name, }
      ctors.push({ name: aux_c, ty: copy_type(c), })
    }
    self.decl.types.push({ name: aux_name, ty: copy_type(j), ctors, })
  }
  result
}

///|
fn NestedElim::nested_of(self : NestedElim, aux : String) -> Expr? {
  for a in self.aux {
    if a.aux == aux {
      return Some(a.nested)
    }
  }
  None
}

///|
fn[T] fail_restore(reason : String) -> T raise KernelError {
  fail("failed to restore nested inductive types, \{reason}")
}

///|
/// Translates e (a type or rule of the auxiliary declaration, starting with
/// binders for the parameters) back to the nested types: `Iaux As is` becomes
/// `I Ds is`, `Iaux.c As fields` becomes `I.c Ds fields`, and auxiliary
/// recursors are renamed by rec_names.
fn NestedElim::restore_nested(
  self : NestedElim,
  e : Expr,
  rec_names : @hashmap.HashMap[String, String],
) -> Expr raise KernelError {
  let is_pi = e.node is Pi(..)
  let as_ = []
  let mut e = e
  for _ in self.params {
    match e.node {
      Pi(name=n, ty=t, body=b, info=bi) | Lam(name=n, ty=t, body=b, info=bi) => {
        as_.push(fvar(n, instantiate_rev(t, as_), bi))
        e = b
      }
      _ => fail_restore("fewer binders than parameters")
    }
  }
  let e = instantiate_rev(e, as_)
  let np = self.params.length()
  let with_as = (nested : Expr) => {
    instantiate_rev(abstract_fvars(nested, self.params), as_)
  }
  fn restore(e : Expr) -> Expr raise KernelError {
    rewrite(e, (t, _) => {
      if t.node is Const(c, ls) && rec_names.get(c) is Some(r) {
        return Some(cnst(r, ls))
      }
      let (f, args) = t.app_args()
      guard f.node is Const(fname, _) else { return None }
      if self.nested_of(fname) is Some(nested) {
        if args.length() < np {
          fail_restore("auxiliary type is not applied to all parameters")
        }
        return Some(mk_apps(with_as(nested), args[np:].map(restore)))
      }
      if self.aux_ctors.get(fname) is Some(c) {
        if args.length() < np {
          fail_restore("auxiliary constructor is not applied to all parameters")
        }
        guard self.nested_of(c.ty) is Some(nested) else {
          abort("invariant: \{c.ty} is an auxiliary type")
        }
        let (i, i_args) = with_as(nested).app_args()
        guard i.node is Const(_, ils) else {
          abort("invariant: a nested occurrence is headed by a constant")
        }
        let ctor = mk_apps(cnst(c.orig, ils), i_args)
        return Some(mk_apps(ctor, args[np:].map(restore)))
      }
      None
    })
  }

  let e = restore(e)
  if is_pi {
    mk_pi(as_, e)
  } else {
    mk_lam(as_, e)
  }
}

///|
/// Translates the constants of the auxiliary declaration (as returned by
/// InductiveChecker::run) back to the original declaration d.
fn NestedElim::restore(
  self : NestedElim,
  d : MutualDecl,
  consts : Array[ConstantInfo],
) -> Array[ConstantInfo] raise KernelError {
  let main = d.types[0].name
  let rec_names : @hashmap.HashMap[String, String] = @hashmap.HashMap([])
  for i, t in self.decl.types[d.types.length():] {
    rec_names[t.name + ".rec"] = "\{main}.rec_\{i + 1}"
  }
  let out = []
  for c in consts {
    match c.kind {
      Induct(iv) =>
        if self.nested_of(c.name) is None {
          out.push({ ..c, kind: Induct({ ..iv, all: d.names(), }), })
        }
      Ctor(_) =>
        if !self.aux_ctors.contains(c.name) {
          out.push({ ..c, ty: self.restore_nested(c.ty, @hashmap.HashMap([])), })
        }
      Rec(rv) => {
        let (name, induct) = match rec_names.get(c.name) {
          // Its major premise is the nested occurrence, and its rules are for
          // the nested type's constructors.
          Some(r) => {
            guard self.nested_of(rv.induct) is Some(nested) &&
              nested.head().node is Const(h, _) else {
              abort("invariant: \{rv.induct} is an auxiliary type")
            }
            (r, h)
          }
          None => (c.name, rv.induct)
        }
        let rules = []
        for rule in rv.rules {
          let ctor = match self.aux_ctors.get(rule.ctor) {
            Some(a) => a.orig
            None => rule.ctor
          }
          rules.push({
            ctor,
            num_fields: rule.num_fields,
            rhs: self.restore_nested(rule.rhs, rec_names),
          })
        }
        out.push({
          name,
          level_params: c.level_params,
          ty: self.restore_nested(c.ty, rec_names),
          kind: Rec({ ..rv, induct, rules, }),
        })
      }
      _ =>
        abort(
          "invariant: \{c.name} is an inductive type, constructor or recursor",
        )
    }
  }
  out
}

///|
/// Type checks what restoration produced, in the final environment: the
/// nested occurrences `I Ds` (the Ds do not appear in the auxiliary
/// declaration, so they were not checked), the constructor types, and the
/// recursor types and rules.
fn NestedElim::check(
  self : NestedElim,
  d : MutualDecl,
  consts : Array[ConstantInfo],
) -> Unit raise KernelError {
  let tc = TypeChecker::new(self.env, d.lparams)
  for a in self.aux {
    tc.infer(a.nested) |> ignore
  }
  for c in consts {
    let tc = TypeChecker::new(self.env, c.level_params)
    match c.kind {
      Ctor(_) => tc.ensure_sort(tc.infer(c.ty)) |> ignore
      Rec(rv) => {
        tc.ensure_sort(tc.infer(c.ty)) |> ignore
        for r in rv.rules {
          tc.infer(r.rhs) |> ignore
        }
      }
      _ => ()
    }
  }
}
