// Entry points for interactive use (see tutorial/playground): asking the
// kernel about a term outside of checking a declaration, adding inductive
// types without a claimed recursor, and undoing additions.

///|
/// Type checks e, whose universe parameters are level_params, and returns its
/// type.
pub fn Env::infer_expr(
  self : Env,
  level_params : Array[String],
  e : Expr,
) -> Expr raise KernelError {
  TypeChecker::new(self, level_params).infer(e)
}

///|
/// The weak head normal form of e (unfolding definitions).
pub fn Env::whnf_expr(
  self : Env,
  level_params : Array[String],
  e : Expr,
) -> Expr raise KernelError {
  TypeChecker::new(self, level_params).whnf(e)
}

///|
/// The weak head normal form of e without unfolding definitions: only β, ζ,
/// projections and recursors (ι).
pub fn Env::whnf_core_expr(
  self : Env,
  level_params : Array[String],
  e : Expr,
) -> Expr raise KernelError {
  TypeChecker::new(self, level_params).whnf_core(e)
}

///|
/// Whether a and b are definitionally equal.
pub fn Env::is_def_eq_expr(
  self : Env,
  level_params : Array[String],
  a : Expr,
  b : Expr,
) -> Bool raise KernelError {
  TypeChecker::new(self, level_params).is_def_eq(a, b)
}

///|
/// Whether the type t is a proposition.
pub fn Env::is_prop_expr(
  self : Env,
  level_params : Array[String],
  t : Expr,
) -> Bool raise KernelError {
  TypeChecker::new(self, level_params).is_prop(t)
}

///|
/// Checks and adds the (mutual) inductive types `types` with constructors
/// `ctors`, generating their recursors instead of comparing them with ones
/// claimed by an exporter. Returns the names of the constants added.
pub fn Env::add_inductive_generated(
  self : Env,
  types : Array[ConstantInfo],
  ctors : Array[ConstantInfo],
) -> Array[String] raise KernelError {
  let before : @hashmap.HashMap[String, Unit] = @hashmap.HashMap([])
  for n, _ in self.consts {
    before[n] = ()
  }
  let d = Decl::Inductive(types, ctors, [])
  self.in_scratch(d, () => self.add_inductive(types, ctors, [], claimed=false))
  let names = []
  for n, _ in self.consts {
    if !before.contains(n) {
      names.push(n)
    }
  }
  names
}

///|
/// Removes a constant from the environment (clearing cached instantiations).
pub fn Env::remove_const(self : Env, name : String) -> Unit {
  self.remove(name)
}

///|
/// Calls `visit` on every constant name referenced in `self`'s type, value or
/// recursor rules.
pub fn ConstantInfo::for_each_const(
  self : ConstantInfo,
  visit : (String) -> Unit,
) -> Unit {
  let seen : @hashmap.HashMap[Int64, Unit] = @hashmap.HashMap([])
  fn go(e : Expr) -> Unit {
    if seen.contains(e.id) {
      return
    }
    seen[e.id] = ()
    match e.node {
      Const(n, _) => visit(n)
      App(f, a) => {
        go(f)
        go(a)
      }
      Lam(ty~, body~, ..) | Pi(ty~, body~, ..) => {
        go(ty)
        go(body)
      }
      Let(_, t, v, b) => {
        go(t)
        go(v)
        go(b)
      }
      Proj(_, _, s) => go(s)
      _ => ()
    }
  }
  for e in self.exprs() {
    go(e)
  }
}

///|
/// Whether a ≤ b for every assignment of the universe parameters.
pub fn level_leq(a : Level, b : Level) -> Bool {
  a.leq(b)
}

///|
/// Whether a = b for every assignment of the universe parameters.
pub fn level_equiv(a : Level, b : Level) -> Bool {
  a.equiv(b)
}

///|
/// The level with trivial max/imax nodes removed.
pub fn level_simplify(l : Level) -> Level {
  l.simplify()
}

///|
/// Substitutes `levels[i]` for each universe parameter `names[i]` in l.
pub fn level_instantiate(
  l : Level,
  names : Array[String],
  levels : Array[Level],
) -> Level {
  l.instantiate(names, levels)
}

///|
/// Replaces bound variable #0 in body with v (which must be closed), shifting
/// the other loose bound variables down: the body of a binder, opened.
pub fn instantiate_bvar(body : Expr, v : Expr) -> Expr {
  instantiate(body, v)
}

///|
/// Substitutes `levels[i]` for each universe parameter `names[i]` in e.
pub fn instantiate_level_params(
  e : Expr,
  names : Array[String],
  levels : Array[Level],
) -> Expr {
  instantiate_lparams(e, names, levels)
}
