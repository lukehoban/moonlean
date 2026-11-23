///|
test "hash consing" {
  let nat_ = cnst("Nat", [])
  let mk = (x : String) => {
    lam(x, nat_, app(cnst("Nat.succ", []), bvar(0)), Default)
  }
  assert_true(physical_equal(mk("x"), mk("x")), msg="equal terms not shared")
  assert_true(
    physical_equal(mk("x"), mk("y")),
    msg="alpha-equivalent terms not shared",
  )
  let five = nat(@bigint.BigInt::from_int(5))
  assert_true(physical_equal(five, nat(@bigint.BigInt::from_int(5))))
  assert_false(physical_equal(cnst("List", [Succ(Zero)]), cnst("List", [Zero])))
  assert_false(
    physical_equal(
      lam("x", nat_, bvar(0), Default),
      pi("x", nat_, bvar(0), Default),
    ),
  )
}

///|
test "instantiate_rev and abstract_fvars" {
  let nat_ = cnst("Nat", [])
  let x = fvar("x", nat_, Default)
  let y = fvar("y", nat_, Default)
  let f = cnst("f", [])
  // fun z => f x y z  abstracted over [x, y] is  fun z => f #2 #1 #0
  let e = lam("z", nat_, app(app(app(f, x), y), bvar(0)), Default)
  let abs = abstract_fvars(e, [x, y])
  let want = lam(
    "z",
    nat_,
    app(app(app(f, bvar(2)), bvar(1)), bvar(0)),
    Default,
  )
  assert_true(physical_equal(abs, want), msg="abstract_fvars = \{abs}")
  let back = instantiate_rev(abs, [x, y])
  assert_true(physical_equal(back, e), msg="instantiate_rev = \{back}")
  // Variables beyond the substitution are shifted down.
  let r = instantiate_rev(bvar(3), [x, y])
  assert_true(physical_equal(r, bvar(1)), msg="shifted to \{r}")
}

///|
test "expr printing uses binder names" {
  let e = pi(
    "n",
    cnst("Nat", []),
    app(app(cnst("Eq", []), bvar(0)), bvar(1)),
    Default,
  )
  assert_eq(Show::to_string(e), "((n : Nat) → (Eq n #1))")
}
