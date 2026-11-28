// Soundness audit against the kernel fixes around Lean v4.33.1 (issue #18):
// lean4#14806 (is_def_eq cache), lean4#14807 (is_prop), lean4#14582 (uniform
// occurrences) and lean4#14576 (projections in nested parameters). The
// declarations Lean's kernel rejects are either exported with
// debug.skipKernelTC (tests/lean/Soundness.lean) or, for inductive types,
// which that option does not cover, built here.

///|
/// Adds every declaration of the export, like `moonlean -k`: the environment and
/// the error of each rejected declaration.
fn load_keep_going(file : String) -> (@kernel.Env, Map[String, String]) raise {
  let env = @kernel.Env::new()
  let errors = Map([])
  for d in load_decls(file~) {
    let msg = add_error(env, d)
    if msg != "" {
      errors[d.name()] = msg
    }
  }
  (env, errors)
}

///|
/// An inductive type with the given constructors (name, fields, type) and a
/// dummy exported recursor: the declaration is accepted up to the comparison
/// with the generated recursor.
fn inductive(
  name : String,
  level_params~ : Array[String] = [],
  num_params~ : Int32 = 0,
  ty~ : @kernel.Expr = @kernel.sort(one),
  ctors : Array[(String, Int32, @kernel.Expr)],
) -> @kernel.Decl {
  Inductive(
    [
      {
        name,
        level_params,
        ty,
        kind: Induct({
          num_params,
          num_indices: 0,
          all: [name],
          ctors: ctors.map(c => name + "." + c.0),
          num_nested: 0,
          is_rec: true,
          is_reflexive: false,
        }),
      },
    ],
    ctors.mapi((i, c) => {
      let (cname, num_fields, cty) = c
      {
        name: name + "." + cname,
        level_params,
        ty: cty,
        kind: Ctor({ induct: name, idx: i, num_params, num_fields, }),
      }
    }),
    [
      {
        name: name + ".rec",
        level_params,
        ty: prop,
        kind: Rec({
          induct: name,
          num_params,
          num_indices: 0,
          num_motives: 1,
          num_minors: ctors.length(),
          rules: [],
          k: false,
        }),
      },
    ],
  )
}

///|
fn c(n : String) -> @kernel.Expr {
  @kernel.cnst(n, [])
}

///|
let bool_ : @kernel.Expr = c("Bool")

///|
fn eq_bool(a : @kernel.Expr, b : @kernel.Expr) -> @kernel.Expr {
  apps(@kernel.cnst("Eq", [one]), [bool_, a, b])
}

///|
fn refl_bool(a : @kernel.Expr) -> @kernel.Expr {
  apps(@kernel.cnst("Eq.refl", [one]), [bool_, a])
}

///|
fn defn(name : String, ty : @kernel.Expr, value : @kernel.Expr) -> @kernel.Decl {
  Single({ name, level_params: [], ty, kind: Defn(value, Abbrev), })
}

///|
/// The export: the declarations Lean accepts are accepted, and exactly those
/// it rejects are rejected.
test "soundness export" {
  let (env, errors) = load_keep_going("reject/soundness.ndjson")
  let want = {
    // lean4#14807: the type of IsProp.proposition's type is stuck, not Prop.
    "IsProp.observe": "type expected",
    "IsProp.boom": "unknown constant IsProp.observe",
    "Proj.wrongProj": "projection of non-structure value",
  }
  for name, msg in errors {
    guard want.get(name) is Some(w) else { fail("rejected \{name}: \{msg}") }
    assert_true(msg.contains(w), msg="\{name}: got \{msg}, want \{w}")
  }
  for name, _ in want {
    assert_true(errors.contains(name), msg="accepted \{name}")
  }
  for
    n in [
      "IsProp.Owner", "IsProp.proposition", "DefEq.Gate.rec", "NonTrans.ac", "Proj.rightProj",
      "Proj.H.rec", "Proj.V.rec", "Proj.Id1.rec", "Proj.Id2.rec", "Proj.K.rec", "Proj.T.rec",
    ] {
    assert_true(env.get(n) is Some(_), msg="\{n} missing")
  }
}

///|
/// lean4#14806: is_def_eq must be a function of its arguments. With
/// a ≡ b ≡ c but a ≢ c (see Soundness.lean), a = c by rfl is rejected even
/// right after a = b and b = c were checked in the same declaration.
test "is_def_eq does not depend on earlier queries" {
  let (a, b, cc) = (c("NonTrans.a"), c("NonTrans.b"), c("NonTrans.c"))
  let env = load_keep_going("reject/soundness.ndjson").0
  assert_eq(add_error(env, thm("ab", eq_bool(a, b), refl_bool(a))), "")
  assert_eq(add_error(env, thm("bc", eq_bool(b, cc), refl_bool(b))), "")
  let after = @kernel.let_in(
    "ab",
    eq_bool(a, b),
    refl_bool(a),
    @kernel.let_in("bc", eq_bool(b, cc), refl_bool(b), refl_bool(a)),
  )
  for
    d in [
      thm("ac", eq_bool(a, cc), refl_bool(a)),
      thm("ac'", eq_bool(a, cc), after),
    ] {
    let msg = add_error(env, d)
    assert_true(
      msg.contains("expected to have type"),
      msg="\{d.name()}: got \{msg}",
    )
  }
}

///|
/// lean4#14806's exploit (kernel_is_def_eq_equiv_manager_1.lean): Owner.step
/// has a field whose type, Gate.rec … Owner … h, reduces to Owner (making it
/// recursive) only if K-like reduction finds the indices of h's type defeq to
/// those of Gate.intro's: fb ≡ fc, fa ≡ fb, fa ≡ fa and fa ≡ fc. Lean's old
/// union-find cache answered the last from the first two, and then generated a
/// recursor whose type and rules disagreed on the field being recursive.
test "rejects recursive field hidden behind non-transitive defeq" {
  let gate = (names : Array[String]) => {
    (x : @kernel.Expr) => {
      apps(c("DefEq.Gate"), [x, ..names.map(n => @kernel.app(c(n), x))])
    }
  }
  let owner = (indices : Array[String]) => {
    let (x, h) = (bv(1), bv(0))
    // fun i j k l (proof : Gate x i j k l) => Type
    let motive = lam(
      "i",
      bool_,
      lam(
        "j",
        bool_,
        lam(
          "k",
          bool_,
          lam(
            "l",
            bool_,
            lam(
              "proof",
              apps(c("DefEq.Gate"), [bv(5), bv(3), bv(2), bv(1), bv(0)]),
              @kernel.sort(one),
            ),
          ),
        ),
      ),
    )
    let child = apps(
      @kernel.cnst("DefEq.Gate.rec", [Succ(one)]),
      [x, motive, c("Owner"), ..indices.map(n => @kernel.app(c(n), x)), h],
    )
    inductive("Owner", [
      ("base", 0, c("Owner")),
      (
        "step",
        3,
        pi(
          "x",
          bool_,
          pi("h", gate(indices)(bv(0)), pi("child", child, c("Owner"))),
        ),
      ),
    ])
  }
  let env = load_keep_going("reject/soundness.ndjson").0
  // Indices exactly those of Gate.intro: the field is recursive, and the
  // declaration is only rejected for its dummy recursor.
  let ok = owner(["NonTrans.fc", "NonTrans.fb", "NonTrans.fa", "NonTrans.fc"])
  let msg = add_error(env, ok)
  assert_true(msg.contains("recursor Owner.rec"), msg~)
  let bad = owner(["NonTrans.fb", "NonTrans.fa", "NonTrans.fa", "NonTrans.fa"])
  let msg = add_error(env, bad)
  assert_true(msg.contains("non positive") || msg.contains("non valid"), msg~)
}

///|
/// lean4#14576/#14577 and lean4#14582: occurrences of the types being
/// declared must be applied to the parameters and universe levels, even where
/// whnf erases them or in the parameters of a nested occurrence, which the
/// auxiliary types drop; and those parameters must be well typed.
test "rejects non-uniform and ill-typed nested occurrences" {
  let w = c("Proj.W")
  let w_false = @kernel.app(c("Proj.W.mk"), c("Bool.false"))
  let l = (e : @kernel.Expr) => @kernel.app(c("Proj.L"), e)
  let ty1 = pi("w", w, @kernel.sort(one))
  let cases = [
    // E : W → Type | mk : (w : W) → L' (E w) w.1.1 → E w (lean4#14576)
    (
      inductive("E", num_params=1, ty=ty1, [
        (
          "mk",
          1,
          pi(
            "w",
            w,
            pi(
              "l",
              apps(c("Proj.L'"), [
                @kernel.app(c("E"), bv(0)),
                @kernel.proj("Proj.C", 0, @kernel.proj("Proj.C", 0, bv(0))),
              ]),
              @kernel.app(c("E"), bv(1)),
            ),
          ),
        ),
      ]),
      "projection",
    ),
    // E : W → Type | mk : (w : W) → L (E (W.mk false)) → E w
    (
      inductive("E", num_params=1, ty=ty1, [
        (
          "mk",
          1,
          pi(
            "w",
            w,
            pi("l", l(@kernel.app(c("E"), w_false)), @kernel.app(c("E"), bv(1))),
          ),
        ),
      ]),
      "must be applied to the parameters",
    ),
    // F : W → Type | mk : (w : W) → L2 (F w) ((fun g => g (W.mk false)) F) → F w
    (
      inductive("F", num_params=1, ty=ty1, [
        (
          "mk",
          1,
          pi(
            "w",
            w,
            pi(
              "l",
              apps(c("Proj.L2"), [
                @kernel.app(c("F"), bv(0)),
                @kernel.app(lam("g", ty1, @kernel.app(bv(0), w_false)), c("F")),
              ]),
              @kernel.app(c("F"), bv(1)),
            ),
          ),
        ),
      ]),
      "must be applied to the parameters",
    ),
    // G : W → Type → Type | mk : (w : W) → L (G w (G (W.mk false))) → G w Nat
    (
      inductive(
        "G",
        num_params=1,
        ty=pi("w", w, pi("i", @kernel.sort(one), @kernel.sort(one))),
        [
          (
            "mk",
            1,
            pi(
              "w",
              w,
              pi(
                "l",
                l(apps(c("G"), [bv(0), @kernel.app(c("G"), w_false)])),
                apps(c("G"), [bv(1), nat_]),
              ),
            ),
          ),
        ],
      ),
      "must be applied to the parameters",
    ),
    // D : Type → Type | mk : (p : Type) → Ignore (D Nat) → D p: whnf erases D Nat.
    (
      inductive(
        "D",
        num_params=1,
        ty=pi("p", @kernel.sort(one), @kernel.sort(one)),
        [
          (
            "mk",
            1,
            pi(
              "p",
              @kernel.sort(one),
              pi(
                "x",
                @kernel.app(c("Proj.Ignore"), @kernel.app(c("D"), nat_)),
                @kernel.app(c("D"), bv(1)),
              ),
            ),
          ),
        ],
      ),
      "must be applied to the parameters",
    ),
    // U.{u, v} : Type → Type | mk : (p : Type) → L (U.{v, u} p) → U.{u, v} p
    (
      inductive(
        "U",
        level_params=["u", "v"],
        num_params=1,
        ty=pi("p", @kernel.sort(one), @kernel.sort(one)),
        [
          (
            "mk",
            1,
            pi(
              "p",
              @kernel.sort(one),
              pi(
                "x",
                l(
                  @kernel.app(
                    @kernel.cnst("U", [Param("v"), Param("u")]),
                    bv(0),
                  ),
                ),
                @kernel.app(@kernel.cnst("U", [Param("u"), Param("v")]), bv(1)),
              ),
            ),
          ),
        ],
      ),
      "must be applied to the parameters",
    ),
  ]
  let env = load_keep_going("reject/soundness.ndjson").0
  for case in cases {
    let (decl, want) = case
    let msg = add_error(env, decl)
    assert_true(
      msg.contains(want),
      msg="\{decl.name()}: got \{msg}, want \{want}",
    )
  }
}

///|
/// Hand-made declarations that misuse projections or universe levels.
test "rejects bad projections and level arguments" {
  let mk_true = @kernel.app(c("Proj.C.mk"), c("Bool.true"))
  let cases = [
    // C has one field
    (
      defn("idx", bool_, @kernel.proj("Proj.C", 1, mk_true)),
      "function expected",
    ),
    // the right value, under the wrong structure name
    (defn("name", bool_, @kernel.proj("Proj.W", 0, mk_true)), "projection"),
    // C.mk has no universe parameters
    (
      defn(
        "lvl",
        c("Proj.C"),
        @kernel.app(@kernel.cnst("Proj.C.mk", [Zero]), c("Bool.true")),
      ),
      "universe",
    ),
    // Eq takes one universe level
    (
      defn(
        "lvl2",
        prop,
        apps(@kernel.cnst("Eq", [one, one]), [
          bool_,
          c("Bool.true"),
          c("Bool.true"),
        ]),
      ),
      "universe",
    ),
  ]
  let env = load_keep_going("reject/soundness.ndjson").0
  for case in cases {
    let (decl, want) = case
    let msg = add_error(env, decl)
    assert_true(
      msg.contains(want),
      msg="\{decl.name()}: got \{msg}, want \{want}",
    )
  }
  assert_eq(
    add_error(env, defn("ok", bool_, @kernel.proj("Proj.C", 0, mk_true))),
    "",
  )
}

///|
/// Features of the RH proof (tests/lean/Probes.lean), and its mutual reflexive
/// PCert/OCert, whose recursor must be generated exactly.
test "probes export" {
  let env = load_env(file="probes.ndjson")
  for
    n in [
      "PCert.rec", "OCert.rec", "pcertDepth", "loopy", "eagerT", "bigPow", "bvAdd",
      "bvMul", "charToNat", "intDiv", "intDivNeg",
    ] {
    assert_true(env.get(n) is Some(_), msg="\{n} missing")
  }
  let msg = tamper_inductive("probes.ndjson", "PCert", (_, recs) => {
    swap_rules(recs, "PCert.rec")
  })
  assert_true(msg.contains("does not match"), msg~)
  // PCert.node's h is reflexive: dropping isReflexive must be noticed.
  let msg = tamper_inductive("probes.ndjson", "PCert", (types, _) => {
    guard types[0].kind is Induct(iv) else { fail("not an inductive") }
    types[0] = { ..types[0], kind: Induct({ ..iv, is_reflexive: false, }), }
  })
  assert_true(msg.contains("isReflexive"), msg~)
}
