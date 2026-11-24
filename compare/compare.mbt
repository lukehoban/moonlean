///|
/// Comparator mode: checks that a solution export proves the same statements
/// as a challenge export and uses only allowed axioms. This is a port of the
/// checks in leanprover/comparator (Comparator/Compare.lean and
/// Comparator/Axioms.lean).
///
/// Both exports must be parsed in the same process. Exprs are hash-consed, so
/// equal ids mean structurally equal terms, whatever indices each export used.
/// As with Lean's `Expr.eqv`, binder names and binder info are not compared.
pub struct Index {
  consts : @hashmap.HashMap[String, @kernel.ConstantInfo]
}

///|
/// Indexes the constants of an export by name.
pub fn Index::new(decls : Array[@kernel.Decl]) -> Index {
  let consts = @hashmap.HashMap([])
  for d in decls {
    match d {
      Single(c) => consts.set(c.name, c)
      Inductive(types, ctors, recs) =>
        for cs in [types, ctors, recs] {
          for c in cs {
            consts.set(c.name, c)
          }
        }
    }
  }
  { consts, }
}

///|
pub fn Index::get(self : Index, name : String) -> @kernel.ConstantInfo? {
  self.consts.get(name)
}

///|
/// Constants the kernel treats specially (Nat/String literals, GMP-accelerated
/// Nat operations, quotients and so on). If the solution has one, it must
/// match the challenge's, so a solution cannot redefine a primitive. This is
/// comparator's `primitiveTargets` and `builtinTargets`, plus the names nael's
/// kernel hardcodes.
let primitives : Array[String] = [
  "Nat", "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod",
  "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
  "Nat.log2", "String", "String.mk", "String.ofList", "Char", "Char.ofNat", "List",
  "Bool", "Eq", "eagerReduce", "optParam", "autoParam", "semiOutParam", "outParam",
  "Quot", "Quot.mk", "Quot.lift", "Quot.ind",
]

///|
/// The declarations to pass to lean4export for both the challenge and the
/// solution: the theorems, the allowed axioms and the kernel's primitives.
pub fn export_targets(
  theorems : Array[String],
  allowed_axioms : Array[String],
) -> Array[String] {
  [..theorems, ..allowed_axioms, ..primitives]
}

///|
/// Calls f on the name of every constant that occurs in e, including the
/// structure names of projections. Subterms already in `seen` are skipped, so
/// a walk that shares `seen` visits each shared subterm once. The walk uses
/// an explicit stack, because export terms can be very deep.
fn each_const(
  e : @kernel.Expr,
  seen : @hashset.HashSet[Int32],
  f : (String) -> Unit,
) -> Unit {
  let stack = [e]
  while stack.pop() is Some(e) {
    if seen.contains(e.id) {
      continue
    }
    seen.add(e.id)
    match e.node {
      Const(n, _) => f(n)
      App(a, b) | Lam(ty=a, body=b, ..) | Pi(ty=a, body=b, ..) => {
        stack.push(b)
        stack.push(a)
      }
      Let(_, t, v, b) => {
        stack.push(b)
        stack.push(v)
        stack.push(t)
      }
      Proj(n, _, s) => {
        f(n)
        stack.push(s)
      }
      FVar(_, t, _) => stack.push(t)
      BVar(_) | Sort(_) | NatLit(_) | StrLit(_) => ()
    }
  }
}

///|
/// Calls f on every constant c depends on: those in its type and value, plus
/// the related inductive types, constructors and recursor rules (comparator's
/// `runForUsedConsts`).
fn each_dep(
  c : @kernel.ConstantInfo,
  seen : @hashset.HashSet[Int32],
  f : (String) -> Unit,
) -> Unit {
  each_const(c.ty, seen, f)
  match c.kind {
    Defn(v, _) | Thm(v) | Opaque(v) => each_const(v, seen, f)
    Induct(i) => {
      i.ctors.each(f)
      i.all.each(f)
    }
    Ctor(k) => f(k.induct)
    Rec(r) => {
      f(r.induct)
      for rule in r.rules {
        f(rule.ctor)
        each_const(rule.rhs, seen, f)
      }
    }
    Axiom | Quot(_) => ()
  }
}

///|
fn same_hints(a : @kernel.Hints, b : @kernel.Hints) -> Bool {
  match (a, b) {
    (OpaqueHint, OpaqueHint) | (Abbrev, Abbrev) => true
    (Regular(h), Regular(g)) => h == g
    _ => false
  }
}

///|
fn same_kind(a : @kernel.ConstKind, b : @kernel.ConstKind) -> Bool {
  match (a, b) {
    (Axiom, Axiom) => true
    (Defn(v, h), Defn(w, g)) => v == w && same_hints(h, g)
    (Thm(v), Thm(w)) | (Opaque(v), Opaque(w)) => v == w
    (Induct(x), Induct(y)) =>
      x.num_params == y.num_params &&
      x.num_indices == y.num_indices &&
      x.all == y.all &&
      x.ctors == y.ctors &&
      x.num_nested == y.num_nested &&
      x.is_rec == y.is_rec &&
      x.is_reflexive == y.is_reflexive
    (Ctor(x), Ctor(y)) =>
      x.induct == y.induct &&
      x.idx == y.idx &&
      x.num_params == y.num_params &&
      x.num_fields == y.num_fields
    (Rec(x), Rec(y)) =>
      x.induct == y.induct &&
      x.num_params == y.num_params &&
      x.num_indices == y.num_indices &&
      x.num_motives == y.num_motives &&
      x.num_minors == y.num_minors &&
      x.k == y.k &&
      x.rules.length() == y.rules.length() &&
      x.rules
      .iter()
      .zip(y.rules.iter())
      .all(p => {
        let (r, s) = p
        r.ctor == s.ctor && r.num_fields == s.num_fields && r.rhs == s.rhs
      })
    (Quot(k), Quot(l)) => k == l
    _ => false
  }
}

///|
/// Whether two constants are identical: name, universe parameters, type,
/// kind and value.
fn same_const(a : @kernel.ConstantInfo, b : @kernel.ConstantInfo) -> Bool {
  a.name == b.name &&
  a.level_params == b.level_params &&
  a.ty == b.ty &&
  same_kind(a.kind, b.kind)
}

///|
/// A worklist of constant names that remembers which constant first reached
/// each name, so errors can say why a constant was needed.
priv struct Worklist {
  stack : Array[String]
  via : @hashmap.HashMap[String, String] // name -> the constant that added it ("" for roots)
}

///|
fn Worklist::new() -> Worklist {
  { stack: [], via: @hashmap.HashMap([]), }
}

///|
fn Worklist::push(self : Worklist, name : String, from : String) -> Unit {
  if !self.via.contains(name) {
    self.via.set(name, from)
    self.stack.push(name)
  }
}

///|
/// " (via a → b → name)" for a name that was not a root, else "".
fn Worklist::path(self : Worklist, name : String) -> String {
  let names = [name]
  for n = name; self.via.get(n) is Some(from) && from != ""; n = from {
    names.push(from)
  }
  if names.length() == 1 {
    return ""
  }
  names.rev_in_place()
  " (via " + names.join(" → ") + ")"
}

///|
/// Checks that each theorem has the same statement in both exports, and that
/// everything those statements depend on is identical in both.
///
/// For each target, both exports must have a theorem with that name, the same
/// universe parameters and the same type. Every constant reachable from the
/// targets' types must then be identical in both exports. That covers the
/// constants' types, values, constructors and recursors, recursively. Only
/// the proofs of the targets themselves are not compared. Primitives and allowed
/// axioms that occur in the solution must match too. Returns the errors found,
/// or [] if the statements match.
///
/// Export both modules with the same `export_targets`, as comparator does, so
/// both exports contain the primitives and axioms the solution could use.
pub fn compare_statements(
  challenge : Index,
  solution : Index,
  theorems : Array[String],
  allowed_axioms : Array[String],
) -> Array[String] {
  let errors = []
  let targets = @hashset.from_array(theorems)
  let work = Worklist::new()
  for n in primitives {
    if solution.get(n) is Some(_) {
      work.push(n, "")
    }
  }
  for n in allowed_axioms {
    if solution.get(n) is Some(_) {
      work.push(n, "")
    }
  }
  for t in theorems {
    work.push(t, "")
  }
  let seen = @hashset.HashSet([])
  while work.stack.pop() is Some(n) {
    let path = work.path(n)
    match (challenge.get(n), solution.get(n)) {
      (None, _) => errors.push("\{n}: not found in the challenge\{path}")
      (_, None) => errors.push("\{n}: not found in the solution\{path}")
      (Some(c), Some(s)) if targets.contains(n) => {
        if !(c.kind is Thm(_)) || !(s.kind is Thm(_)) {
          errors.push("\{n}: not a theorem in both exports")
        } else if c.level_params != s.level_params || c.ty != s.ty {
          errors.push("\{n}: statement does not match the challenge")
        }
        each_const(c.ty, seen, d => work.push(d, n))
      }
      (Some(c), Some(s)) =>
        if same_const(c, s) {
          each_dep(s, seen, d => work.push(d, n))
        } else {
          errors.push(
            "\{n}: differs between the challenge and the solution\{path}",
          )
        }
    }
  }
  errors
}

///|
/// The axioms one target theorem depends on.
pub(all) struct AxiomUse {
  theorem : String
  axioms : Array[String] // sorted (shorter names first)
}

///|
/// Walks the dependency closure of each theorem in the solution, including
/// proofs, and collects the axioms it reaches. Any axiom not in `allowed` is
/// an error, for example sorryAx, Lean.ofReduceBool, Lean.trustCompiler or a
/// custom axiom. A missing dependency, or a target that is not a theorem, is
/// also an error. Returns the axioms each theorem uses and the errors found.
pub fn audit_axioms(
  solution : Index,
  theorems : Array[String],
  allowed : Array[String],
) -> (Array[AxiomUse], Array[String]) {
  let allowed = @hashset.from_array(allowed)
  let uses = []
  let errors = []
  for t in theorems {
    match solution.get(t) {
      None => {
        errors.push("\{t}: not found in the solution")
        continue
      }
      Some(c) if !(c.kind is Thm(_)) => {
        errors.push("\{t}: not a theorem in the solution")
        continue
      }
      _ => ()
    }
    let work = Worklist::new()
    work.push(t, "")
    let seen = @hashset.HashSet([])
    let axioms = []
    while work.stack.pop() is Some(n) {
      guard solution.get(n) is Some(c) else {
        errors.push("\{t}: \{n} not found in the solution\{work.path(n)}")
        continue
      }
      if c.kind is Axiom {
        axioms.push(n)
        if !allowed.contains(n) {
          errors.push("\{t}: uses disallowed axiom \{n}\{work.path(n)}")
        }
      }
      each_dep(c, seen, d => work.push(d, n))
    }
    axioms.sort()
    uses.push({ theorem: t, axioms, })
  }
  (uses, errors)
}
