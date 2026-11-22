///|
/// A universe level: 0 | succ l | max l1 l2 | imax l1 l2 | u.
#derive(Eq, Hash)
pub(all) enum Level {
  Zero
  Succ(Level)
  Max(Level, Level)
  IMax(Level, Level)
  Param(String)
}

///|
pub impl Show for Level with fn output(self, out) {
  match self {
    Zero => out.write_string("0")
    Succ(_) => {
      let mut n = 0
      let mut l = self
      while l is Succ(inner) {
        n += 1
        l = inner
      }
      out.write_string(if l is Zero { "\{n}" } else { "\{l}+\{n}" })
    }
    Max(a, b) => out.write_string("(max \{a} \{b})")
    IMax(a, b) => out.write_string("(imax \{a} \{b})")
    Param(n) => out.write_string(n)
  }
}

///|
fn Level::has_param(self : Level) -> Bool {
  match self {
    Zero => false
    Succ(l) => l.has_param()
    Max(a, b) | IMax(a, b) => a.has_param() || b.has_param()
    Param(_) => true
  }
}

///|
/// The universe parameters mentioned in the level.
fn Level::params(self : Level, out : Array[String]) -> Unit {
  match self {
    Zero => ()
    Succ(l) => l.params(out)
    Max(a, b) | IMax(a, b) => {
      a.params(out)
      b.params(out)
    }
    Param(n) => out.push(n)
  }
}

///|
/// Substitutes `levels[i]` for each parameter `names[i]`.
fn Level::instantiate(
  self : Level,
  names : ArrayView[String],
  levels : ArrayView[Level],
) -> Level {
  match self {
    Zero => Zero
    Succ(l) => Succ(l.instantiate(names, levels))
    Max(a, b) => Max(a.instantiate(names, levels), b.instantiate(names, levels))
    IMax(a, b) =>
      IMax(a.instantiate(names, levels), b.instantiate(names, levels))
    Param(n) =>
      match names.search(n) {
        Some(i) => levels[i]
        None => self
      }
  }
}

///|
/// A syntactic check that the level is never 0.
fn Level::is_not_zero(self : Level) -> Bool {
  match self {
    Zero | Param(_) => false
    Succ(_) => true
    Max(a, b) => a.is_not_zero() || b.is_not_zero()
    IMax(_, b) => b.is_not_zero()
  }
}

///|
/// Removes trivial max/imax nodes.
fn Level::simplify(self : Level) -> Level {
  match self {
    Zero | Param(_) => self
    Succ(l) => Succ(l.simplify())
    Max(a, b) =>
      match (a.simplify(), b.simplify()) {
        (Zero, l) | (l, Zero) => l
        (a, b) => Max(a, b)
      }
    IMax(a, b) =>
      match (a.simplify(), b.simplify()) {
        (_, Zero) => Zero
        (a, b) if b.is_not_zero() => Max(a, b).simplify()
        (Zero, b) => b
        (a, b) => IMax(a, b)
      }
  }
}

///|
/// The parameter to case-split on to eliminate the first imax, if any.
fn Level::imax_decider(self : Level) -> String? {
  match self {
    Zero | Param(_) => None
    Succ(l) => l.imax_decider()
    Max(a, b) =>
      match a.imax_decider() {
        None => b.imax_decider()
        p => p
      }
    IMax(_, b) => b.zero_decider()
  }
}

///|
/// A parameter that decides whether the level is zero.
fn Level::zero_decider(self : Level) -> String? {
  match self {
    Param(n) => Some(n)
    Max(a, b) =>
      match a.zero_decider() {
        None => b.zero_decider()
        p => p
      }
    IMax(_, b) => b.zero_decider()
    Zero | Succ(_) => None
  }
}

///|
/// Flattens an imax-free level into a max of `param + offset` terms
/// (`param` is None for a plain offset).
fn Level::flatten(
  self : Level,
  k : Int32,
  out : Array[(String?, Int32)],
) -> Unit {
  match self {
    Zero => out.push((None, k))
    Succ(l) => l.flatten(k + 1, out)
    Max(a, b) => {
      a.flatten(k, out)
      b.flatten(k, out)
    }
    Param(n) => out.push((Some(n), k))
    IMax(_, _) => abort("flatten: unexpected imax")
  }
}

///|
/// Decides whether `a <= b` for every assignment of the parameters.
///
/// imax is eliminated by case-splitting a parameter p into p = 0 and
/// p = succ p. What remains is a max of `param + k` terms, which is easy to
/// compare.
fn Level::leq(a : Level, b : Level) -> Bool {
  let a = a.simplify()
  let b = b.simplify()
  match (a.imax_decider(), b.imax_decider()) {
    (Some(p), _) | (_, Some(p)) => {
      let names = [p]
      let leq_at = (v : Level) => {
        a.instantiate(names, [v]).leq(b.instantiate(names, [v]))
      }
      leq_at(Zero) && leq_at(Succ(Param(p)))
    }
    _ => {
      let xs = []
      let ys = []
      a.flatten(0, xs)
      b.flatten(0, ys)
      xs
      .iter()
      .all(x => ys.iter().any(y => x.1 <= y.1 && (x.0 is None || x.0 == y.0)))
    }
  }
}

///|
/// Decides whether two levels are equal under every assignment.
fn Level::equiv(a : Level, b : Level) -> Bool {
  a == b || (a.leq(b) && b.leq(a))
}

///|
fn levels_equiv(as_ : Array[Level], bs : Array[Level]) -> Bool {
  as_.length() == bs.length() &&
  as_.iter().zip(bs.iter()).all(p => p.0.equiv(p.1))
}

///|
fn param_levels(names : Array[String]) -> Array[Level] {
  names.map(n => Param(n))
}
