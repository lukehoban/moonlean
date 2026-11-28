///|
/// Infers types, reduces terms and decides definitional equality in the
/// context of one declaration (whose universe parameters are level_params).
/// Caches are keyed by node, which (thanks to hash-consing) means by
/// structure, and live as long as the checker.
priv struct TypeChecker {
  env : Env
  level_params : Array[String]
  infer_cache : @hashmap.HashMap[Expr, Expr] // types computed with full checking
  infer_only_cache : @hashmap.HashMap[Expr, Expr] // types computed without checking
  whnf_core_cache : @hashmap.HashMap[Expr, Expr]
  whnf_core_cheap_cache : @hashmap.HashMap[Expr, Expr] // whnf_core with cheap_proj
  whnf_cache : @hashmap.HashMap[Expr, Expr]
  eqv_cache : @hashmap.HashMap[(Expr, Expr), Bool] // IsDefEq results, successes and failures
  same_head_failed : @hashset.HashSet[(Expr, Expr)] // same-head pairs whose arguments differ
  mut depth : Int32 // nested infer/whnf/is_def_eq calls (see enter)
}

///|
fn TypeChecker::new(env : Env, level_params : Array[String]) -> TypeChecker {
  {
    env,
    level_params,
    infer_cache: @hashmap.HashMap([]),
    infer_only_cache: @hashmap.HashMap([]),
    whnf_core_cache: @hashmap.HashMap([]),
    whnf_core_cheap_cache: @hashmap.HashMap([]),
    whnf_cache: @hashmap.HashMap([]),
    eqv_cache: @hashmap.HashMap([]),
    same_head_failed: @hashset.HashSet([]),
    depth: 0,
  }
}

///|
/// Enters one more nested infer/whnf/is_def_eq call; the caller leaves it
/// with `defer { self.depth -= 1 }`. These calls recurse on the stack, so
/// without a limit a term that needs very deep recursion would overflow it
/// and crash the whole process. Past env.max_depth, only the declaration
/// being checked fails.
fn TypeChecker::enter(self : TypeChecker) -> Unit raise KernelError {
  if self.depth >= self.env.max_depth {
    fail("deep recursion (more than \{self.env.max_depth} nested calls)")
  }
  self.depth += 1
}

///|
/// Type checks e and returns its type.
fn TypeChecker::infer(self : TypeChecker, e : Expr) -> Expr raise KernelError {
  self.infer_core(e, false)
}

///|
/// The type of e, assuming e is already known to be well typed.
fn TypeChecker::infer_type(
  self : TypeChecker,
  e : Expr,
) -> Expr raise KernelError {
  self.infer_core(e, true)
}

///|
fn TypeChecker::infer_core(
  self : TypeChecker,
  e : Expr,
  only : Bool,
) -> Expr raise KernelError {
  let cache = if only { self.infer_only_cache } else { self.infer_cache }
  if cache.get(e) is Some(t) {
    return t
  }
  self.enter()
  defer {
    self.depth -= 1
  }
  let t = match e.node {
    BVar(i) => fail("unexpected bound variable #\{i}")
    FVar(_, ty, _) => ty
    Sort(l) => {
      if !only {
        self.check_level(l)
      }
      sort(Succ(l))
    }
    Const(n, ls) => self.infer_const(e, n, ls, only)
    App(_, _) => self.infer_app(e, only)
    Lam(..) => {
      let (fvs, body) = self.open_binders(e, false, ty => {
        if !only {
          self.ensure_sort(self.infer(ty)) |> ignore
        }
      })
      mk_pi(fvs, self.infer_core(body, only))
    }
    Pi(..) => self.infer_pi(e, only)
    Let(_, ty, v, body) => {
      if !only {
        self.ensure_sort(self.infer(ty)) |> ignore
        let vt = self.infer(v)
        if !self.is_def_eq(vt, ty) {
          let (vt, ty) = show_mismatch(vt, ty)
          fail("let value has type \{vt} but is expected to have type \{ty}")
        }
      }
      self.infer_core(instantiate(body, v), only) // zeta
    }
    NatLit(_) => self.literal_type("Nat")
    StrLit(_) => self.literal_type("String")
    Proj(s, i, x) => self.infer_proj(e, s, i, x, only)
  }
  cache[e] = t
  t
}

///|
fn TypeChecker::literal_type(
  self : TypeChecker,
  n : String,
) -> Expr raise KernelError {
  if self.env.get(n) is None {
    fail("literal used before \{n} was declared")
  }
  cnst(n, [])
}

///|
fn TypeChecker::check_level(
  self : TypeChecker,
  l : Level,
) -> Unit raise KernelError {
  let ps = []
  l.params(ps)
  for p in ps {
    if !self.level_params.contains(p) {
      fail("undeclared universe parameter \{p}")
    }
  }
}

///|
fn TypeChecker::infer_const(
  self : TypeChecker,
  e : Expr,
  n : String,
  ls : Array[Level],
  only : Bool,
) -> Expr raise KernelError {
  guard self.env.get(n) is Some(info) else { fail("unknown constant \{n}") }
  if info.level_params.length() != ls.length() {
    fail(
      "\{n} expects \{info.level_params.length()} universe levels, got \{ls.length()}",
    )
  }
  if !only {
    for l in ls {
      self.check_level(l)
    }
  }
  self.env.instantiate(info, e, false)
}

///|
/// Infers `f a1 ... an`, checking each argument against the expected domain
/// unless `only`. (Lean: infer_app.)
fn TypeChecker::infer_app(
  self : TypeChecker,
  e : Expr,
  only : Bool,
) -> Expr raise KernelError {
  let (f, args) = e.app_args()
  let check = if only {
    None
  } else {
    Some(fn(a : Expr, dom : Expr) -> Unit raise KernelError {
      let at = self.infer(a)
      if !self.is_def_eq(at, dom) {
        fail(
          "application type mismatch: argument\n  \{a}\nhas type\n  \{at}\nbut is expected to have type\n  \{dom}",
        )
      }
    })
  }
  self.instantiate_pis(self.infer_core(f, only), args, check)
}

///|
/// Instantiates the leading Pi binders of t with args, calling check (if any)
/// on each argument and its expected type. Consecutive Pis are consumed
/// syntactically and substituted together; whnf is only used when t is not
/// already a Pi.
fn TypeChecker::instantiate_pis(
  self : TypeChecker,
  t : Expr,
  args : ArrayView[Expr],
  check : ((Expr, Expr) -> Unit raise KernelError)?,
) -> Expr raise KernelError {
  let mut t = t
  let mut j = 0 // t's loose bound variables refer to args[j:i]
  for i, a in args {
    if !(t.node is Pi(..)) {
      t = self.ensure_pi(instantiate_rev(t, args[j:i]))
      j = i
    }
    guard t.node is Pi(ty=dom, body~, ..) else {
      abort("invariant: ensure_pi returns a Pi")
    }
    if check is Some(check) {
      check(a, instantiate_rev(dom, args[j:i]))
    }
    t = body
  }
  instantiate_rev(t, args[j:])
}

///|
/// Opens the leading Lam (or, if is_pi, Pi) binders of e, calling visit on
/// each binder's instantiated type. Returns the new free variables and the
/// instantiated body.
fn TypeChecker::open_binders(
  _ : TypeChecker,
  e : Expr,
  is_pi : Bool,
  visit : (Expr) -> Unit raise KernelError,
) -> (Array[Expr], Expr) raise KernelError {
  let fvs = []
  let mut e = e
  while (e.node, is_pi)
        is ((Lam(name=n, ty=t, body=b, info=bi), false)
        | (Pi(name=n, ty=t, body=b, info=bi), true)) {
    let ty = instantiate_rev(t, fvs)
    visit(ty)
    fvs.push(fvar(n, ty, bi))
    e = b
  }
  (fvs, instantiate_rev(e, fvs))
}

///|
fn TypeChecker::infer_pi(
  self : TypeChecker,
  e : Expr,
  only : Bool,
) -> Expr raise KernelError {
  let levels = []
  let (_, body) = self.open_binders(e, true, ty => {
    levels.push(self.ensure_sort(self.infer_core(ty, only)))
  })
  let l = self.ensure_sort(self.infer_core(body, only))
  sort(levels.rev_fold(init=l, (acc, u) => IMax(u, acc)))
}

///|
/// The type of field idx of the structure value s. Earlier fields that later
/// field types depend on are replaced by projections.
fn TypeChecker::infer_proj(
  self : TypeChecker,
  e : Expr,
  sname : String,
  idx : Int32,
  s : Expr,
  only : Bool,
) -> Expr raise KernelError {
  let st = self.whnf(self.infer_core(s, only))
  let (head, args) = st.app_args()
  guard head.node is Const(hn, hls) && hn == sname else {
    fail("projection of non-structure value: \{e}")
  }
  guard self.env.single_ctor_no_indices(hn) is Some(ctor) &&
    ctor.kind is Ctor(cv) &&
    args.length() == cv.num_params else {
    fail("projection of non-structure type \{hn}")
  }
  let is_prop_type = self.is_prop(st)
  let mut t = instantiate_lparams(ctor.ty, ctor.level_params, hls)
  t = self.instantiate_pis(t, args, None)
  for i in 0..<idx {
    guard self.ensure_pi(t).node is Pi(ty=dom, body~, ..) else {
      abort("invariant: ensure_pi returns a Pi")
    }
    if body.bvar_range > 0 && is_prop_type && !self.is_prop(dom) {
      fail("cannot project data out of a proof: \{e}")
    }
    t = instantiate(body, proj(sname, i, s))
  }
  guard self.ensure_pi(t).node is Pi(ty=field, ..) else {
    abort("invariant: ensure_pi returns a Pi")
  }
  if is_prop_type && !self.is_prop(field) {
    fail("cannot project data out of a proof: \{e}")
  }
  field
}

///|
fn TypeChecker::ensure_sort(
  self : TypeChecker,
  t : Expr,
) -> Level raise KernelError {
  if t.node is Sort(l) {
    return l
  }
  guard self.whnf(t).node is Sort(l) else { fail("type expected, got \{t}") }
  l
}

///|
/// Returns t, or its whnf, if it is a Pi.
fn TypeChecker::ensure_pi(
  self : TypeChecker,
  t : Expr,
) -> Expr raise KernelError {
  if t.node is Pi(..) {
    return t
  }
  let r = self.whnf(t)
  guard r.node is Pi(..) else { fail("function expected, got \{t}") }
  r
}

///|
/// Whether the type t is a proposition (t : Prop). The type of t must reduce
/// to a sort: answering false for a stuck one would let infer_proj project
/// data out of a proof (lean4#14807).
fn TypeChecker::is_prop(self : TypeChecker, t : Expr) -> Bool raise KernelError {
  self.ensure_sort(self.infer_type(t)).simplify() is Zero
}
