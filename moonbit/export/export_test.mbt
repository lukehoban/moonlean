///|
fn load_decls(file~ : String = "basic.ndjson") -> Array[@kernel.Decl] raise {
  @export.parse(@fs.read_file_to_string("../tests/lean/\{file}"))
}

///|
fn load_env(file~ : String = "basic.ndjson") -> @kernel.Env raise {
  let env = @kernel.Env::new()
  for d in load_decls(file~) {
    env.add(d)
  }
  env
}

///|
/// The error env.add reports for d, or "" if it is accepted.
fn add_error(env : @kernel.Env, d : @kernel.Decl) -> String {
  try {
    env.add(d)
    ""
  } catch {
    @kernel.KernelError(msg) => msg
  }
}

///|
test "parse reports line" {
  let input =
    #|{"in":1,"str":{"pre":0,"str":"x"}}
    #|{"ie":0,"sort":0}
    #|{"ie":1,"app":{"fn":0,"arg":7}}
  let msg = try {
    @export.parse(input) |> ignore
    ""
  } catch {
    @export.ExportError(msg) => msg
  }
  assert_true(msg.contains("line 3: unknown expression index 7"), msg~)
}

///|
test "basic export" {
  let env = load_env()
  for i in 1..<=10 {
    let n = if i < 10 { "test0\{i}" } else { "test\{i}" }
    assert_true(env.get(n) is Some(_), msg="\{n} missing")
  }
}

// Expression helpers.

///|
let prop : @kernel.Expr = @kernel.sort(Zero)

///|
let one : @kernel.Level = Succ(Zero)

///|
let nat_ : @kernel.Expr = @kernel.cnst("Nat", [])

///|
fn pi(n : String, ty : @kernel.Expr, body : @kernel.Expr) -> @kernel.Expr {
  @kernel.pi(n, ty, body, Default)
}

///|
fn lam(n : String, ty : @kernel.Expr, body : @kernel.Expr) -> @kernel.Expr {
  @kernel.lam(n, ty, body, Default)
}

///|
fn bv(i : Int32) -> @kernel.Expr {
  @kernel.bvar(i)
}

///|
fn lit(n : Int32) -> @kernel.Expr {
  @kernel.nat(@bigint.BigInt::from_int(n))
}

///|
fn apps(f : @kernel.Expr, args : Array[@kernel.Expr]) -> @kernel.Expr {
  args.fold(init=f, @kernel.app)
}

///|
fn eq_nat(a : @kernel.Expr, b : @kernel.Expr) -> @kernel.Expr {
  apps(@kernel.cnst("Eq", [one]), [nat_, a, b])
}

///|
fn refl_nat(a : @kernel.Expr) -> @kernel.Expr {
  apps(@kernel.cnst("Eq.refl", [one]), [nat_, a])
}

///|
fn of_nat(n : Int32) -> @kernel.Expr {
  apps(@kernel.cnst("OfNat.ofNat", [Zero]), [
    nat_,
    lit(n),
    apps(@kernel.cnst("instOfNatNat", []), [lit(n)]),
  ])
}

///|
fn add(a : @kernel.Expr, b : @kernel.Expr) -> @kernel.Expr {
  let inst = apps(@kernel.cnst("instHAdd", [Zero]), [
    nat_,
    @kernel.cnst("instAddNat", []),
  ])
  apps(@kernel.cnst("HAdd.hAdd", [Zero, Zero, Zero]), [
    nat_, nat_, nat_, inst, a, b,
  ])
}

///|
fn succ(e : @kernel.Expr) -> @kernel.Expr {
  @kernel.app(@kernel.cnst("Nat.succ", []), e)
}

///|
fn thm(name : String, ty : @kernel.Expr, value : @kernel.Expr) -> @kernel.Decl {
  Single({ name, level_params: [], ty, kind: Thm(value), })
}

///|
test "accepts" {
  let env = load_env()
  // 2 + 2 = 4 by computation on literals
  env.add(
    thm(
      "two_add_two",
      eq_nat(add(of_nat(2), of_nat(2)), of_nat(4)),
      refl_nat(of_nat(4)),
    ),
  )
  // n + 1 = Nat.succ n
  env.add(
    thm(
      "add_one",
      pi("n", nat_, eq_nat(add(bv(0), of_nat(1)), succ(bv(0)))),
      lam("n", nat_, refl_nat(succ(bv(0)))),
    ),
  )
}

///|
test "rejects" {
  let bad = @kernel.cnst("Bad", [])
  let cases : Array[(@kernel.Decl, String)] = [
    // (P Q : Prop) → P → Q → P  :=  fun P Q hp hq => hq
    (
      thm(
        "bad_proj",
        pi("P", prop, pi("Q", prop, pi("hp", bv(1), pi("hq", bv(1), bv(3))))),
        lam(
          "P",
          prop,
          lam("Q", prop, lam("hp", bv(1), lam("hq", bv(1), bv(0)))),
        ),
      ),
      "expected to have type",
    ),
    // (n : Nat) → n + 1 = n  :=  fun n => Eq.refl n
    (
      thm(
        "bad_succ",
        pi("n", nat_, eq_nat(add(bv(0), of_nat(1)), bv(0))),
        lam("n", nat_, refl_nat(bv(0))),
      ),
      "expected to have type",
    ),
    // (n : Nat) → 0 + n = n is true, but not by computation
    (
      thm(
        "bad_zero_add",
        pi("n", nat_, eq_nat(add(of_nat(0), bv(0)), bv(0))),
        lam("n", nat_, refl_nat(bv(0))),
      ),
      "expected to have type",
    ),
    // 2 + 2 = 5
    (
      thm(
        "bad_arith",
        eq_nat(add(of_nat(2), of_nat(2)), of_nat(5)),
        refl_nat(of_nat(4)),
      ),
      "expected to have type",
    ),
    // theorems must be propositions
    (thm("bad_thm", nat_, lit(0)), "not a proposition"),
    // universe parameters must be declared
    (
      Single({
        name: "bad_univ",
        level_params: [],
        ty: @kernel.sort(Param("v")),
        kind: Axiom,
      }),
      "undeclared universe parameter",
    ),
    // names must be fresh
    (
      Single({ name: "Nat", level_params: [], ty: prop, kind: Axiom, }),
      "already been declared",
    ),
    // inductive Bad | mk : (Bad → Prop) → Bad
    (
      Inductive(
        [
          {
            name: "Bad",
            level_params: [],
            ty: @kernel.sort(one),
            kind: Induct({
              num_params: 0,
              num_indices: 0,
              ctors: ["Bad.mk"],
              num_nested: 0,
              is_rec: true,
              is_reflexive: false,
            }),
          },
        ],
        [
          {
            name: "Bad.mk",
            level_params: [],
            ty: pi("f", pi("x", bad, prop), bad),
            kind: Ctor({ induct: "Bad", idx: 0, num_params: 0, num_fields: 1, }),
          },
        ],
        [
          {
            name: "Bad.rec",
            level_params: [],
            ty: prop,
            kind: Rec({
              induct: "Bad",
              num_params: 0,
              num_indices: 0,
              num_motives: 1,
              num_minors: 1,
              rules: [],
              k: false,
            }),
          },
        ],
      ),
      "non-positive",
    ),
  ]
  for c in cases {
    let (decl, want) = c
    let env = load_env()
    let msg = add_error(env, decl)
    assert_true(
      msg.contains(want),
      msg="\{decl.name()}: got \{msg}, want \{want}",
    )
  }
}

///|
/// The kernel must not trust the exporter's recursor rules.
test "rejects tampered recursor" {
  let env = @kernel.Env::new()
  for d in load_decls() {
    if d is Inductive([{ name: "Nat", .. }], _, [{ kind: Rec(rv), .. }]) {
      // Make Nat.rec on zero return the succ minor premise.
      let (r0, r1) = (rv.rules[0], rv.rules[1])
      rv.rules[0] = { ..r0, rhs: r1.rhs, }
      rv.rules[1] = { ..r1, rhs: r0.rhs, }
      let msg = add_error(env, d)
      assert_true(
        msg.contains("does not match"),
        msg="tampered Nat.rec: got \{msg}",
      )
      return
    }
    env.add(d)
  }
  fail("Nat not found")
}

///|
test "quotient and string exports" {
  assert_true(load_env(file="funext.ndjson").get("funextTarget") is Some(_))
  let env = load_env(file="strdecide.ndjson")
  assert_true(env.get("strDecideTarget") is Some(_))
  // "ab" ++ "c" = s := Eq.refl s
  let string = @kernel.cnst("String", [])
  let inst = apps(@kernel.cnst("instHAppendOfAppend", [Zero]), [
    string,
    @kernel.cnst("instAppendString", []),
  ])
  let lhs = apps(@kernel.cnst("HAppend.hAppend", [Zero, Zero, Zero]), [
    string,
    string,
    string,
    inst,
    @kernel.str("ab"),
    @kernel.str("c"),
  ])
  let str_refl = (s : String) => {
    thm(
      "refl_\{s}",
      apps(@kernel.cnst("Eq", [one]), [string, lhs, @kernel.str(s)]),
      apps(@kernel.cnst("Eq.refl", [one]), [string, @kernel.str(s)]),
    )
  }
  assert_eq(add_error(env, str_refl("abc")), "")
  assert_true(add_error(env, str_refl("abd")).contains("expected to have type"))
}
