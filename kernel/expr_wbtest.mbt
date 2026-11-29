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

///|
/// `f (f (… (f x)))`, n applications deep.
fn nest_apps(n : Int32, x : Expr) -> Expr {
  let mut e = x
  for _ in 0..<n {
    e = app(cnst("f", []), e)
  }
  e
}

///|
test "expr printing is cut off" {
  let s = Show::to_string(nest_apps(5000, cnst("x", [])))
  assert_eq(s.length(), max_expr_chars + 1)
  assert_true(s.has_prefix("(f (f "))
  assert_true(s.has_suffix("…"))
  // Shared subterms that unfold to an exponential size are cut off too.
  let mut e = cnst("x", [])
  for _ in 0..<200 {
    e = app(app(cnst("g", []), e), e)
  }
  assert_eq(Show::to_string(e).length(), max_expr_chars + 1)
  // So are deeply nested ones.
  let s = nest_apps(100000, cnst("x", [])).render(1000000)
  assert_true(s.has_suffix("…" + ")".repeat(max_print_depth)))
}
