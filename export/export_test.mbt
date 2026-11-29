///|
fn load_decls(file~ : String = "basic.ndjson") -> Array[@kernel.Decl] raise {
  @export.parse(@fs.read_file_to_string("tests/lean/\{file}"))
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
test "empty line object" {
  let msg = try {
    @export.parse("{}") |> ignore
    ""
  } catch {
    @export.ExportError(msg) => msg
  }
  assert_true(msg.contains("line 1: missing line kind"), msg~)
}

///|
test "JSON whitespace, escapes and big numbers" {
  // Escapes, non-ASCII text, whitespace and large numbers; the axiom's type is
  // the constant named by the last name, so its name shows what was parsed.
  let input =
    #|{"in":1,"str":{"pre":0,"str":"a\"b"}}
    #|{"in":2,"str":{"pre":1,"str":"\u03b1\ud83d\ude00\/"}}
    #|{ "in" : 3 , "num" : { "pre" : 2 , "i" : 12345678901 } }
    #|{"in":4,"str":{"pre":0,"str":"ax"}}
    #|{"ie":0,"const":{"name":3,"us":[]}}
    #|{"axiom":{"isUnsafe":false,"levelParams":[],"name":4,"type":0}}
  guard @export.parse(input) is [Single(c)] else { fail("expected one axiom") }
  inspect(c.ty, content="a\"b.α😀/.12345678901")
}

///|
/// Parses data fed to a Parser in chunks of the given size.
fn parse_chunked(data : Bytes, size : Int32) -> Array[@kernel.Decl] raise {
  let p = @export.Parser::new()
  let decls = []
  let buf = FixedArray::make(size, b'\x00')
  let chunk = buf.unsafe_reinterpret_as_bytes()
  for start = 0; start < data.length(); start = start + size {
    // Reuse one buffer, as the native command does.
    let len = (data.length() - start).min(size)
    for i in 0..<len {
      buf[i] = data[start + i]
    }
    p.feed(chunk, len~, d => decls.push(d))
  }
  p.finish(d => decls.push(d))
  decls
}

///|
test "parse in chunks" {
  let data = @fs.read_file_to_bytes("tests/lean/mutual.ndjson")
  let whole = @export.parse_bytes(data)
  let names = whole.map(d => d.name())
  // No trailing newline: the last line is completed by finish.
  let trimmed = data[:data.length() - 1].to_owned()
  for size in [1, 2, 3, 7, 64, 1000, 4096, data.length()] {
    let env = @kernel.Env::new()
    let decls = parse_chunked(trimmed, size)
    assert_eq(decls.map(d => d.name()), names)
    for d in decls {
      env.add(d)
    }
  }
  let msg = try {
    parse_chunked(
      b"{\"in\":1,\"str\":{\"pre\":0,\"str\":\"x\"}}\n\n{\"ie\":0,\"bvar\":0}\n{\"ie\":1,\"app\":{\"fn\":0,\"arg\":7}}",
      5,
    )
    |> ignore
    ""
  } catch {
    @export.ExportError(msg) => msg
    e => "\{e}"
  }
  assert_true(msg.contains("line 4: unknown expression index 7"), msg~)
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
              all: ["Bad"],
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
      "non positive",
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
/// Checks each theorem against a fresh environment for the export: accepted if
/// ok, otherwise rejected with a type mismatch.
fn check_theorems(
  file : String,
  cases : Array[@kernel.Decl],
  ok : Bool,
) -> Unit raise {
  let decls = load_decls(file~)
  for d in cases {
    let env = @kernel.Env::new()
    for e in decls {
      env.add(e)
    }
    let msg = add_error(env, d)
    if ok {
      assert_eq(msg, "", msg="rejected \{d.name()}")
    } else {
      assert_true(
        msg.contains("expected to have type"),
        msg="\{d.name()}: got \{msg}, want a type mismatch",
      )
    }
  }
}

// Quotients (tests/lean/funext.ndjson)

///|
test "funext export" {
  let env = load_env(file="funext.ndjson")
  for
    n in [
      "Quot", "Quot.mk", "Quot.lift", "Quot.ind", "Quot.sound", "funext", "funextTarget",
    ] {
    assert_true(env.get(n) is Some(_), msg="\{n} missing")
  }
}

///|
/// (h : ∀ a b, a = b → a+1 = b+1) → Quot.lift Nat.succ h (Quot.mk (· = ·) 3) = n
fn quot_lift_mk(n : Int32) -> @kernel.Decl {
  let succ_ = @kernel.cnst("Nat.succ", [])
  let r = lam("a", nat_, lam("b", nat_, eq_nat(bv(1), bv(0))))
  let h_ty = pi(
    "a",
    nat_,
    pi(
      "b",
      nat_,
      pi(
        "h",
        apps(r, [bv(1), bv(0)]),
        eq_nat(apps(succ_, [bv(2)]), apps(succ_, [bv(1)])),
      ),
    ),
  )
  let mk = apps(@kernel.cnst("Quot.mk", [one]), [nat_, r, lit(3)])
  let lift = apps(@kernel.cnst("Quot.lift", [one, one]), [
    nat_,
    r,
    nat_,
    succ_,
    bv(0),
    mk,
  ])
  thm(
    "quot_lift_mk",
    pi("h", h_ty, eq_nat(lift, lit(n))),
    lam("h", h_ty, refl_nat(lit(n))),
  )
}

///|
test "Quot.lift reduces" {
  check_theorems("funext.ndjson", [quot_lift_mk(4)], true)
  check_theorems("funext.ndjson", [quot_lift_mk(5)], false)
}

///|
/// The kernel builds the quotient constants' types itself: an exported
/// Quot.ind without its induction hypothesis would prove anything about Quot.
test "rejects tampered Quot.ind" {
  let env = @kernel.Env::new()
  for d in load_decls(file="funext.ndjson") {
    if d is Single({ kind: Quot(QuotInd), level_params, .. } as q) {
      let u : @kernel.Level = Param(level_params[0])
      let quot = @kernel.cnst("Quot", [u])
      let rel = pi("a", bv(0), pi("b", bv(1), prop))
      // Π {α : Sort u} {r : α → α → Prop} {β : Quot r → Prop} (q : Quot r), β q
      let ty = pi(
        "α",
        @kernel.sort(u),
        pi(
          "r",
          rel,
          pi(
            "β",
            pi("q", apps(quot, [bv(1), bv(0)]), prop),
            pi("q", apps(quot, [bv(2), bv(1)]), apps(bv(1), [bv(0)])),
          ),
        ),
      )
      let msg = add_error(env, Single({ ..q, ty, }))
      assert_true(msg.contains("expected"), msg="tampered Quot.ind: got \{msg}")
      return
    }
    env.add(d)
  }
  fail("Quot.ind not found")
}

// Strings (tests/lean/strdecide.ndjson)

///|
let string_ : @kernel.Expr = @kernel.cnst("String", [])

///|
fn eq_str(a : @kernel.Expr, b : @kernel.Expr) -> @kernel.Expr {
  apps(@kernel.cnst("Eq", [one]), [string_, a, b])
}

///|
fn append_str(a : String, b : String) -> @kernel.Expr {
  let inst = apps(@kernel.cnst("instHAppendOfAppend", [Zero]), [
    string_,
    @kernel.cnst("instAppendString", []),
  ])
  apps(@kernel.cnst("HAppend.hAppend", [Zero, Zero, Zero]), [
    string_,
    string_,
    string_,
    inst,
    @kernel.str(a),
    @kernel.str(b),
  ])
}

///|
/// a ++ b = c := Eq.refl c
fn str_refl(a : String, b : String, c : String) -> @kernel.Decl {
  thm(
    "refl_\{c}",
    eq_str(append_str(a, b), @kernel.str(c)),
    apps(@kernel.cnst("Eq.refl", [one]), [string_, @kernel.str(c)]),
  )
}

///|
/// a ++ b = c := by decide, i.e. Eq.refl true : decide (a ++ b = c) = true
fn str_decide(a : String, b : String, c : String) -> @kernel.Decl {
  let lhs = append_str(a, b)
  let bool_ = @kernel.cnst("Bool", [])
  let tru = @kernel.cnst("Bool.true", [])
  let dec = apps(@kernel.cnst("Decidable.decide", []), [
    eq_str(lhs, @kernel.str(c)),
    apps(@kernel.cnst("instDecidableEqString", []), [lhs, @kernel.str(c)]),
  ])
  thm(
    "decide_\{c}",
    apps(@kernel.cnst("Eq", [one]), [bool_, dec, tru]),
    apps(@kernel.cnst("Eq.refl", [one]), [bool_, tru]),
  )
}

///|
test "strdecide export" {
  assert_true(
    load_env(file="strdecide.ndjson").get("strDecideTarget") is Some(_),
  )
}

///|
test "string literals" {
  check_theorems(
    "strdecide.ndjson",
    [
      str_refl("ab", "c", "abc"),
      str_refl("", "", ""),
      str_refl("aé", "😀", "aé😀"), // 1-, 2- and 4-byte UTF-8 encodings
      str_decide("ab", "c", "abc"),
    ],
    true,
  )
  check_theorems(
    "strdecide.ndjson",
    [
      str_refl("ab", "c", "abd"),
      str_refl("ab", "c", "ab"),
      str_refl("é", "", "e"),
      str_decide("ab", "c", "abd"),
    ],
    false,
  )
}

// Lazy delta reduction (tests/lean/abbrevargs.ndjson): comparing the
// arguments of the projection `S.a` would unfold `Nat.sub` billions of times.

///|
test "abbrev arguments export" {
  assert_true(
    load_env(file="abbrevargs.ndjson").get("abbrevArgsTarget") is Some(_),
  )
}

///|
/// `(slow n s).a =?= (slow' n s).a` must be decided by unfolding `slow'`
/// lazily, not by first reducing `slow n s` (n = 10^9 steps) to a
/// constructor (tests/lean/projlazy.ndjson).
test "lazy projection comparison export" {
  assert_true(load_env(file="projlazy.ndjson").get("projLazyTarget") is Some(_))
}

// Mutual and nested inductive types (tests/lean/mutual.ndjson, nested.ndjson)

///|
test "mutual and nested exports" {
  let cases = [
    (
      "mutual.ndjson",
      [
        "Even.rec", "Odd.rec", "Tm.rec", "Spine.rec", "Ord'.rec", "even4", "mutualSize",
        "ordDepth",
      ],
    ),
    (
      "nested.ndjson",
      [
        "Tree.rec", "Tree.rec_1", "Rose.rec_1", "Rose.rec_2", "Expr'.rec", "Stmt.rec",
        "Expr'.rec_1", "Lean.Syntax.rec_2", "treeSize", "roseRec", "exprRec", "syntaxRec",
      ],
    ),
  ]
  for c in cases {
    let (file, names) = c
    let env = load_env(file~)
    for n in names {
      assert_true(env.get(n) is Some(_), msg="\{file}: \{n} missing")
    }
  }
}

///|
/// Adds the export's declarations up to the inductive declaration containing
/// type name, which is first modified by tamper; returns the error from adding
/// that declaration.
fn tamper_inductive(
  file : String,
  name : String,
  tamper : (Array[@kernel.ConstantInfo], Array[@kernel.ConstantInfo]) -> Unit raise,
) -> String raise {
  let env = @kernel.Env::new()
  for d in load_decls(file~) {
    if d is Inductive(types, _, recs) && types.iter().any(t => t.name == name) {
      tamper(types, recs)
      return add_error(env, d)
    }
    env.add(d)
  }
  fail("\{name} not found")
}

///|
fn find_rec(recs : Array[@kernel.ConstantInfo], name : String) -> Int32 raise {
  guard recs.search_by(r => r.name == name) is Some(i) else {
    fail("\{name} not found")
  }
  i
}

///|
/// Swaps the right-hand sides of the first two rules of recursor name.
fn swap_rules(recs : Array[@kernel.ConstantInfo], name : String) -> Unit raise {
  guard recs[find_rec(recs, name)].kind is Rec(rv) else { fail("not a rec") }
  let (r0, r1) = (rv.rules[0], rv.rules[1])
  rv.rules[0] = { ..r0, rhs: r1.rhs, }
  rv.rules[1] = { ..r1, rhs: r0.rhs, }
}

///|
/// The exported recursors of mutual and nested types are checked against the
/// generated ones, including those of the auxiliary types (Tree.rec_1, on
/// List Tree).
test "rejects tampered mutual and nested inductives" {
  let cases : Array[
    (
      String,
      String,
      (Array[@kernel.ConstantInfo], Array[@kernel.ConstantInfo]) -> Unit raise,
      String,
    ),
  ] = [
    (
      "mutual.ndjson",
      "Tm",
      (_, recs) => swap_rules(recs, "Spine.rec"),
      "does not match",
    ),
    (
      "mutual.ndjson",
      "Even",
      (_, recs) => {
        let (r0, r1) = (recs[0], recs[1])
        recs[0] = { ..r0, ty: r1.ty, }
        recs[1] = { ..r1, ty: r0.ty, }
      },
      "has type",
    ),
    (
      "mutual.ndjson",
      "Even",
      (_, recs) => {
        recs[find_rec(recs, "Even.rec")] = recs[find_rec(recs, "Odd.rec")]
      },
      "duplicate recursor",
    ),
    (
      "nested.ndjson",
      "Tree",
      (_, recs) => swap_rules(recs, "Tree.rec_1"),
      "does not match",
    ),
    (
      "nested.ndjson",
      "Rose",
      (_, recs) => recs.remove(find_rec(recs, "Rose.rec_2")) |> ignore,
      "expected 3 recursors",
    ),
    (
      "nested.ndjson",
      "Tree",
      (types, _) => {
        guard types[0].kind is Induct(iv) else { fail("not an inductive") }
        types[0] = { ..types[0], kind: Induct({ ..iv, num_nested: 0, }), }
      },
      "numNested",
    ),
  ]
  for c in cases {
    let (file, ty, tamper, want) = c
    let msg = tamper_inductive(file, ty, tamper)
    assert_true(
      msg.contains(want),
      msg="tampered \{ty}: got \{msg}, want \{want}",
    )
  }
}

///|
/// inductive name | mk : fields → name, with a dummy exported recursor.
fn bad_inductive(
  name : String,
  num_params~ : Int32 = 0,
  num_fields : Int32,
  ty~ : @kernel.Expr = @kernel.sort(one),
  ctor : (@kernel.Expr) -> @kernel.Expr,
) -> @kernel.Decl {
  let self_ = @kernel.cnst(name, [])
  Inductive(
    [
      {
        name,
        level_params: [],
        ty,
        kind: Induct({
          num_params,
          num_indices: 0,
          all: [name],
          ctors: [name + ".mk"],
          num_nested: 0,
          is_rec: true,
          is_reflexive: false,
        }),
      },
    ],
    [
      {
        name: name + ".mk",
        level_params: [],
        ty: ctor(self_),
        kind: Ctor({ induct: name, idx: 0, num_params, num_fields, }),
      },
    ],
    [
      {
        name: name + ".rec",
        level_params: [],
        ty: prop,
        kind: Rec({
          induct: name,
          num_params,
          num_indices: 0,
          num_motives: 1,
          num_minors: 1,
          rules: [],
          k: false,
        }),
      },
    ],
  )
}

///|
test "rejects invalid nested inductives" {
  let list = (e : @kernel.Expr) => apps(@kernel.cnst("List", [Zero]), [e])
  let cases = [
    // inductive Bad | mk : List (Bad → Nat) → Bad
    (
      bad_inductive("Bad", 1, self_ => {
        pi("x", list(pi("b", self_, nat_)), self_)
      }),
      "non positive",
    ),
    // inductive Bad | mk : _nested.List_1 → Bad
    (
      bad_inductive("Bad", 1, self_ => {
        pi("x", @kernel.cnst("_nested.List_1", []), self_)
      }),
      "reserved prefix",
    ),
    // inductive Bad | mk : (n : Nat) → List (Fin n × Bad) → Bad: the
    // parameters of a nested occurrence may not depend on fields.
    (
      bad_inductive("Bad", 2, self_ => {
        let prod = apps(@kernel.cnst("Prod", [Zero, Zero]), [
          apps(@kernel.cnst("Fin", []), [bv(0)]),
          self_,
        ])
        pi("n", nat_, pi("x", list(prod), self_))
      }),
      "cannot contain local variables",
    ),
    // inductive Bad | mk : List.{} Bad → Bad
    (
      bad_inductive("Bad", 1, self_ => {
        pi("x", apps(@kernel.cnst("List", []), [self_]), self_)
      }),
      "incorrect number of universe levels",
    ),
  ]
  for c in cases {
    let (decl, want) = c
    let msg = add_error(load_env(file="nested.ndjson"), decl)
    assert_true(msg.contains(want), msg="got \{msg}, want \{want}")
  }
}

///|
/// inductive B (α : Type) | mk : B Nat → B α: parameters must be uniform.
test "rejects non-uniform parameters" {
  let d = bad_inductive(
    "B",
    num_params=1,
    1,
    ty=pi("α", @kernel.sort(one), @kernel.sort(one)),
    b => pi("α", @kernel.sort(one), pi("x", apps(b, [nat_]), apps(b, [bv(1)]))),
  )
  let msg = add_error(load_env(), d)
  assert_true(msg.contains("must be applied to the parameters"), msg~)
}

///|
/// Nat.zero counts as the literal 0 in Nat acceleration: without it,
/// Nat.add Nat.zero 2^62 unfolds Nat.add 2^62 times.
test "Nat.zero literal" {
  let big = @kernel.nat(@bigint.BigInt::from_int64(1L << 62))
  let sum = apps(@kernel.cnst("Nat.add", []), [
    @kernel.cnst("Nat.zero", []),
    big,
  ])
  check_theorems(
    "basic.ndjson",
    [thm("zero_add_big", eq_nat(sum, big), refl_nat(big))],
    true,
  )
}

///|
/// The index of the name `pre.s` in an export, given pre's index.
fn name_index(text : String, pre : String, s : String) -> String raise {
  let suffix = ",\"str\":{\"pre\":\{pre},\"str\":\"\{s}\"}}"
  guard text.find(suffix) is Some(end) else { fail("name \{s} not found") }
  guard text[:end].rev_find("{\"in\":") is Some(start) else {
    fail("name \{s} not found")
  }
  text[start + 6:end].to_owned()
}

///|
/// The kernel does not require constructors to be named after their type. The
/// auxiliary copies of such constructors keep their names, as in Lean, so they
/// clash with the originals instead of being restored to some other constant.
test "rejects nested through oddly named constructor" {
  let text = @fs.read_file_to_string("tests/lean/nested.ndjson")
  let two = name_index(text, "0", "Two")
  let a = name_index(text, two, "a")
  for name in ["c", "Twoa"] {
    let renamed = text.replace(
      old="{\"in\":\{a},\"str\":{\"pre\":\{two},\"str\":\"a\"}}",
      new="{\"in\":\{a},\"str\":{\"pre\":0,\"str\":\"\{name}\"}}",
    )
    let env = @kernel.Env::new()
    let mut msg = ""
    for d in @export.parse(renamed) {
      msg = add_error(env, d)
      if msg != "" {
        break
      }
    }
    assert_true(
      msg.contains("UsesTwo") && msg.contains("already been declared"),
      msg="Two.a renamed to \{name}: got \{msg}",
    )
  }
}

// Projections out of recursive structures (tests/lean/recstruct.ndjson)

///|
test "recursive structure projections" {
  let env = load_env(file="recstruct.ndjson")
  for n in ["RT.xs", "DT.n", "recStructProj", "recStructDep"] {
    assert_true(env.get(n) is Some(_), msg="\{n} missing")
  }
  let rt = @kernel.cnst("RT", [])
  let eq_rt = (a, b) => apps(@kernel.cnst("Eq", [one]), [rt, a, b])
  let zero_eq = eq_nat(lit(0), lit(0))
  let cases : Array[(@kernel.Decl, String)] = [
    // Nat has two constructors.
    (
      thm(
        "nat_proj",
        pi("n", nat_, eq_nat(bv(0), bv(0))),
        lam("n", nat_, refl_nat(@kernel.proj("Nat", 0, bv(0)))),
      ),
      "projection of non-structure type Nat",
    ),
    // Eq is an indexed family.
    (
      thm(
        "eq_proj",
        pi("h", zero_eq, zero_eq),
        lam("h", zero_eq, @kernel.proj("Eq", 0, bv(0))),
      ),
      "projection of non-structure type Eq",
    ),
    // Structure eta does not apply to recursive structures:
    // (x : RT) → x = RT.mk x.1 x.2 is not true by rfl.
    (
      thm(
        "rt_eta",
        pi(
          "x",
          rt,
          eq_rt(
            bv(0),
            apps(@kernel.cnst("RT.mk", []), [
              @kernel.proj("RT", 0, bv(0)),
              @kernel.proj("RT", 1, bv(0)),
            ]),
          ),
        ),
        lam("x", rt, apps(@kernel.cnst("Eq.refl", [one]), [rt, bv(0)])),
      ),
      "expected to have type",
    ),
  ]
  for c in cases {
    let (d, want) = c
    let err = add_error(env, d)
    assert_true(err.contains(want), msg="\{d.name()}: got \{err}")
  }
}

// Quot.lift reached through a projection (tests/lean/quotproj.ndjson)

///|
/// `h0.f` reduces to the partial application `Quot.lift f h`; whnf_core must
/// keep reducing once it is applied to `Quot.mk r a`.
test "projection to partial Quot.lift" {
  let env = load_env(file="quotproj.ndjson")
  assert_true(env.get("quotProj") is Some(_))
}

///|
/// f (f (... (f P))) with n applications of f.
fn nest_f(n : Int32, e : @kernel.Expr) -> @kernel.Expr {
  let f = @kernel.cnst("f", [])
  for i = 0, e = e; i < n; i = i + 1, e = @kernel.app(f, e) {

  } nobreak {
    e
  }
}

///|
test "deep terms fail with an error, not a stack overflow" {
  let prop = @kernel.sort(Zero)
  let ax = (name, ty) => {
    @kernel.Decl::Single({ name, level_params: [], ty, kind: Axiom, })
  }
  // A small limit, so that the test does not depend on the stack size: an
  // unoptimized build uses much more stack per level than the release build
  // that the default limit is chosen for.
  let n = 1000
  let p = @kernel.cnst("P", [])
  let env = @kernel.Env::new(max_depth=100)
  env.add(ax("P", prop))
  env.add(ax("f", pi("x", prop, prop)))
  env.add(
    Single({ name: "Q", level_params: [], ty: prop, kind: Defn(p, Abbrev), }),
  )
  let deep = add_error(env, ax("a", nest_f(n, p)))
  assert_true(deep.has_prefix("a: deep recursion"), msg=deep)
  // The environment is still usable after the failure, and a shallower term,
  // whose check unfolds Q, is fine.
  env.add(ax("b", nest_f(10, p)))
  let q = @kernel.cnst("Q", [])
  assert_eq(add_error(env, thm("t", nest_f(10, q), @kernel.cnst("b", []))), "")
}

///|
test "unsupported declarations are skipped only on request" {
  // An unsafe axiom P, a definition Q using it, an axiom R and a declaration
  // of an unknown kind.
  let input =
    #|{"in":1,"str":{"pre":0,"str":"P"}}
    #|{"in":2,"str":{"pre":0,"str":"Q"}}
    #|{"in":3,"str":{"pre":0,"str":"R"}}
    #|{"in":4,"str":{"pre":0,"str":"S"}}
    #|{"ie":0,"sort":0}
    #|{"ie":1,"const":{"name":1,"us":[]}}
    #|{"axiom":{"isUnsafe":true,"levelParams":[],"name":1,"type":0}}
    #|{"def":{"all":[2],"hints":{"regular":1},"levelParams":[],"name":2,"safety":"safe","type":0,"value":1}}
    #|{"axiom":{"isUnsafe":false,"levelParams":[],"name":3,"type":0}}
    #|{"frob":{"name":4}}
    #|{"def":{"all":[4],"hints":"opaque","levelParams":[],"name":4,"safety":"unsafe","type":0,"value":0}}
  let msg = try {
    @export.parse(input) |> ignore
    ""
  } catch {
    @export.ExportError(msg) => msg
  }
  assert_eq(msg, "line 7: P is unsafe: unsafe declarations are not supported")
  let msg = try {
    @export.parse(
      input.replace(old="\"isUnsafe\":true", new="\"isUnsafe\":false"),
    )
    |> ignore
    ""
  } catch {
    @export.ExportError(msg) => msg
  }
  assert_eq(msg, "line 10: unknown declaration kind frob")
  let skipped = []
  let p = @export.Parser::new(on_unsupported=u => {
    skipped.push("\{u.line} \{u.name} \{u.constants.join(",")}: \{u.reason}")
  })
  let decls = []
  p.feed(@utf8.encode(input), d => decls.push(d.name()))
  p.finish(d => decls.push(d.name()))
  assert_eq(decls, ["Q", "R"])
  assert_eq(skipped, [
    "7 P P: P is unsafe: unsafe declarations are not supported", "10 S S: unknown declaration kind frob",
    "11 S S: S is unsafe: unsafe declarations are not supported",
  ])
}

// Dropping theorem values

///|
/// Checks an export as cmd/moonlean does, dropping theorem values once checked;
/// returns the errors, by declaration.
fn check_dropping(data : Bytes) -> Array[String] raise {
  let p = @export.Parser::new(drop_proofs=true)
  let env = @kernel.Env::new()
  env.drop_theorem_values(n => p.theorem_value(n))
  let errors = []
  let on_decl = d => {
    let msg = add_error(env, d)
    if msg != "" {
      errors.push("\{d.name()}: \{msg}")
    }
  }
  p.feed(data, on_decl)
  p.finish(on_decl)
  errors
}

///|
test "exports check with theorem values dropped" {
  for
    file in [
      "abbrevargs.ndjson", "basic.ndjson", "funext.ndjson", "mutual.ndjson", "nested.ndjson",
      "probes.ndjson", "quotproj.ndjson", "recstruct.ndjson", "strdecide.ndjson",
    ] {
    let errors = check_dropping(@fs.read_file_to_bytes("tests/lean/\{file}"))
    assert_eq(errors, [], msg=file)
  }
}

///|
test "dropped theorem values are rebuilt" {
  // theorem T : ∀ p : Prop, p → p := fun p h => h; e reuses its value's id
  // (no longer built) and bad has a wrong value.
  let input =
    #|{"in":1,"str":{"pre":0,"str":"T"}}
    #|{"in":2,"str":{"pre":0,"str":"p"}}
    #|{"in":3,"str":{"pre":0,"str":"h"}}
    #|{"in":4,"str":{"pre":0,"str":"e"}}
    #|{"in":5,"str":{"pre":0,"str":"bad"}}
    #|{"ie":0,"sort":0}
    #|{"bvar":0,"ie":1}
    #|{"bvar":1,"ie":2}
    #|{"forallE":{"binderInfo":"default","body":2,"name":3,"type":1},"ie":3}
    #|{"forallE":{"binderInfo":"default","body":3,"name":2,"type":0},"ie":4}
    #|{"ie":5,"lam":{"binderInfo":"default","body":1,"name":3,"type":1}}
    #|{"ie":6,"lam":{"binderInfo":"default","body":5,"name":2,"type":0}}
    #|{"thm":{"all":[1],"levelParams":[],"name":1,"type":4,"value":6}}
    #|{"def":{"all":[4],"hints":"abbrev","levelParams":[],"name":4,"safety":"safe","type":4,"value":6}}
    #|{"ie":7,"lam":{"binderInfo":"default","body":2,"name":3,"type":1}}
    #|{"ie":8,"lam":{"binderInfo":"default","body":7,"name":2,"type":0}}
    #|{"thm":{"all":[5],"levelParams":[],"name":5,"type":4,"value":8}}
  let p = @export.Parser::new(drop_proofs=true)
  let env = @kernel.Env::new()
  env.drop_theorem_values(n => p.theorem_value(n))
  let errors = []
  let on_decl = d => {
    let msg = add_error(env, d)
    if msg != "" {
      errors.push(d.name())
    }
  }
  p.feed(@utf8.encode(input), on_decl)
  p.finish(on_decl)
  assert_eq(errors, ["bad"])
  let value = lam(
    "p",
    @kernel.sort(@kernel.Level::Zero),
    lam("h", bv(0), bv(0)),
  )
  assert_true(p.theorem_value("T") == value)
}
