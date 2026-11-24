///|
fn axiom(name : String) -> @kernel.ConstantInfo {
  { name, level_params: [], ty: @kernel.sort(Zero), kind: Axiom, }
}

///|
test "failures are sorted into root causes and cascades" {
  let s = Summary::new()
  s.total = 10
  // An inductive fails: its constructors and recursor are missing too.
  let t = @kernel.Decl::Inductive([axiom("T")], [axiom("T.mk")], [
    axiom("T.rec"),
  ])
  assert_eq(s.fail(1, t, "T: recursor T.rec does not match"), None)
  // A declaration using T.rec, and one using that declaration, cascade from T.
  assert_eq(
    s.fail(3, Single(axiom("f")), "f: unknown constant T.rec"),
    Some("T"),
  )
  assert_eq(s.fail(4, Single(axiom("g")), "g: unknown constant f"), Some("T"))
  // A constant that never was declared is a root cause.
  assert_eq(s.fail(5, Single(axiom("h")), "h: unknown constant U"), None)
  // A constant of a declaration that failed only in another -j worker
  // attributes cascades without being reported here.
  assert_eq(
    s.fail(6, Single(axiom("i")), "i: type expected", reported=false),
    None,
  )
  assert_eq(s.fail(7, Single(axiom("j")), "j: unknown constant i"), Some("i"))
  assert_eq(s.lines(), [
    "root cause: T (2 cascades)", "root cause: h", "checked 5 declarations, 5 failed (2 root causes, 3 cascades)",
  ])
}

///|
test "a successful check is one line" {
  let s = Summary::new()
  s.total = 3
  assert_eq(s.lines(), ["checked 3 declarations"])
}
