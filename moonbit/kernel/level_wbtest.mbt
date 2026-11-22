///|
test "level leq" {
  let u = Param("u")
  let v = Param("v")
  let one = Succ(Zero)
  let cases = [
    (Zero, u, true),
    (u, Max(u, v), true),
    (Max(u, v), Max(v, u), true),
    (Succ(u), u, false),
    (u, IMax(u, v), false), // v = 0
    (IMax(u, v), Max(u, v), true), // imax ≤ max
    (IMax(u, Succ(v)), Max(u, Succ(v)), true),
    (Max(one, IMax(u, v)), Max(one, Max(u, v)), true),
    (IMax(IMax(u, v), v), IMax(u, v), true),
    (one, IMax(u, v), false),
  ]
  for c in cases {
    let (a, b, want) = c
    assert_eq(a.leq(b), want, msg="leq(\{a}, \{b})")
  }
}
