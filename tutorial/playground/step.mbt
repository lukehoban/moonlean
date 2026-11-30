// A small-step reducer that shows weak head normalization one rule at a
// time: β, ζ, δ, ι, projections, quotients and Nat literal arithmetic. It
// follows the kernel's whnf, and checks its result against it: whatever is
// left after the steps it knows is done by the kernel and shown as one step.

///|
let nat_bin_ops : Array[String] = [
  "Nat.add", "Nat.sub", "Nat.mul", "Nat.div", "Nat.mod", "Nat.gcd", "Nat.beq", "Nat.ble",
  "Nat.pow", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
]

///|
priv struct Stepper {
  env : @kernel.Env
  lps : Array[String]
}

///|
/// One reduction step at the head of e: the rule used and the result, or
/// None if e is in weak head normal form (as far as these rules go).
fn Stepper::step(
  self : Stepper,
  e : @kernel.Expr,
) -> (String, @kernel.Expr)? raise @kernel.KernelError {
  match e.node {
    Let(n, _, v, b) =>
      Some(
        (
          "ζ (zeta): substitute the let-bound value of \{display_name(n)}",
          @kernel.instantiate_bvar(b, v),
        ),
      )
    Proj(s, i, x) => self.step_proj(e, s, i, x)
    App(_, _) | Const(_, _) => {
      let (f, args) = app_args(e)
      match f.node {
        Lam(name~, body~, ..) if args.length() > 0 =>
          Some(
            (
              "β (beta): substitute the argument for \{display_name(name)}",
              mk_apps(@kernel.instantiate_bvar(body, args[0]), args[1:]),
            ),
          )
        Const(n, ls) => self.step_const(e, n, ls, args)
        _ =>
          match self.step(f) {
            Some((rule, f1)) => Some((rule, mk_apps(f1, args)))
            None => None
          }
      }
    }
    _ => None
  }
}

///|
fn Stepper::step_proj(
  self : Stepper,
  e : @kernel.Expr,
  s : String,
  i : Int32,
  x : @kernel.Expr,
) -> (String, @kernel.Expr)? raise @kernel.KernelError {
  let (h, xs) = app_args(x)
  if h.node is Const(c, _) &&
    self.env.get(c) is Some({ kind: Ctor(cv), .. }) &&
    cv.num_params + i < xs.length() {
    return Some(
      (
        "proj: field \{i} of the constructor \{c} (\{s} structure projection)",
        xs[cv.num_params + i],
      ),
    )
  }
  match self.step(x) {
    Some((rule, x1)) =>
      Some((rule + "  [in the projected value]", @kernel.proj(s, i, x1)))
    None => self.kernel_rest(e, "proj (reduced by the kernel)")
  }
}

///|
/// The kernel's whnf_core of e, as a step, if it changes e.
fn Stepper::kernel_rest(
  self : Stepper,
  e : @kernel.Expr,
  rule : String,
) -> (String, @kernel.Expr)? raise @kernel.KernelError {
  let r = self.env.whnf_core_expr(self.lps, e)
  if r != e {
    Some((rule, r))
  } else {
    None
  }
}

///|
fn Stepper::step_const(
  self : Stepper,
  e : @kernel.Expr,
  n : String,
  ls : Array[@kernel.Level],
  args : Array[@kernel.Expr],
) -> (String, @kernel.Expr)? raise @kernel.KernelError {
  guard self.env.get(n) is Some(c) else { return None }
  match c.kind {
    Defn(v, hint) => {
      if nat_bin_ops.contains(n) && args.length() == 2 {
        // Reduce the arguments to literals first, then compute.
        let mut all_lits = true
        for k, a in args {
          if !(a.node is NatLit(_)) {
            match self.step(a) {
              Some((rule, a1)) => {
                let args1 = args.copy()
                args1[k] = a1
                return Some(
                  (
                    rule + "  [in an argument of \{n}]",
                    mk_apps(@kernel.cnst(n, ls), args1),
                  ),
                )
              }
              None => all_lits = false
            }
          }
        }
        if all_lits {
          let r = self.env.whnf_expr(self.lps, e)
          return Some(
            (
              "Nat literal arithmetic: \{n} on literals is computed directly with big integers, without unfolding",
              r,
            ),
          )
        }
      }
      let h = match hint {
        Abbrev => "abbrev"
        OpaqueHint => "opaque hint"
        Regular(k) => "height \{k}"
      }
      Some(
        (
          "δ (delta): unfold \{n} (\{h})",
          mk_apps(@kernel.instantiate_level_params(v, c.level_params, ls), args),
        ),
      )
    }
    Rec(r) => {
      let major_idx = r.num_params +
        r.num_motives +
        r.num_minors +
        r.num_indices
      if args.length() <= major_idx {
        return None
      }
      let major = args[major_idx]
      let (mh, margs) = app_args(major)
      if mh.node is Const(ctor, _) {
        for rule in r.rules {
          if rule.ctor == ctor && margs.length() >= rule.num_fields {
            let rhs = @kernel.instantiate_level_params(
              rule.rhs,
              c.level_params,
              ls,
            )
            let pre = r.num_params + r.num_motives + r.num_minors
            let res = mk_apps(
              mk_apps(
                mk_apps(rhs, args[:pre]),
                margs[margs.length() - rule.num_fields:],
              ),
              args[major_idx + 1:],
            )
            return Some(
              ("ι (iota): \{n} applied to the constructor \{ctor}", res),
            )
          }
        }
      }
      if major.node is NatLit(v) {
        let as_ctor = if v == 0N {
          @kernel.cnst("Nat.zero", [])
        } else {
          @kernel.app(@kernel.cnst("Nat.succ", []), @kernel.nat(v - 1N))
        }
        let args1 = args.copy()
        args1[major_idx] = as_ctor
        return Some(
          (
            "Nat literal \{v} seen as a constructor application, so that \{n} can reduce",
            mk_apps(@kernel.cnst(n, ls), args1),
          ),
        )
      }
      match self.step(major) {
        Some((rule, m1)) => {
          let args1 = args.copy()
          args1[major_idx] = m1
          Some(
            (
              rule + "  [in the major premise of \{n}]",
              mk_apps(@kernel.cnst(n, ls), args1),
            ),
          )
        }
        None =>
          self.kernel_rest(
            e,
            if r.k {
              "ι (iota) for a K-like recursor: the major premise is replaced by the constructor its type forces"
            } else {
              "ι (iota) after structure η / literal expansion (by the kernel)"
            },
          )
      }
    }
    Quot(QuotLift) | Quot(QuotInd) => {
      let (major_idx, f_idx) = if c.kind is Quot(QuotLift) {
        (5, 3)
      } else {
        (4, 3)
      }
      if args.length() <= major_idx {
        return None
      }
      let major = args[major_idx]
      let (mh, margs) = app_args(major)
      if mh.node is Const("Quot.mk", _) && margs.length() == 3 {
        return Some(
          (
            "Quot: \{n} applied to Quot.mk reduces to the function applied to the element",
            mk_apps(@kernel.app(args[f_idx], margs[2]), args[major_idx + 1:]),
          ),
        )
      }
      match self.step(major) {
        Some((rule, m1)) => {
          let args1 = args.copy()
          args1[major_idx] = m1
          Some(
            (
              rule + "  [in the quotient argument of \{n}]",
              mk_apps(@kernel.cnst(n, ls), args1),
            ),
          )
        }
        None => None
      }
    }
    _ => None
  }
}

///|
/// The steps from e to its weak head normal form.
fn Stepper::trace(
  self : Stepper,
  e : @kernel.Expr,
  max_steps : Int32,
) -> Array[(String, @kernel.Expr)] raise @kernel.KernelError {
  let steps = []
  let mut cur = e
  while steps.length() < max_steps {
    match self.step(cur) {
      Some((rule, next)) => {
        steps.push((rule, next))
        cur = next
      }
      None => break
    }
  }
  if steps.length() < max_steps {
    let w = self.env.whnf_expr(self.lps, cur)
    if w != cur {
      steps.push(("the kernel's whnf finishes the reduction", w))
    }
  }
  steps
}
