// Comparing the exporter's inductive declaration and recursors with the ones
// the kernel checked and generated (see Env::add_inductive). The exported
// constants are never trusted directly: they must agree with ours.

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
      abort("invariant: claimed constructor \{c.name} was checked")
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
    let (got, expected) = show_mismatch(claimed.ty, rec.ty)
    fail("recursor \{rec.name} has type\n  \{got}\nexpected\n  \{expected}")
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
