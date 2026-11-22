package kernel

// Quotient types are built into the kernel (Lean: quot.cpp). The exporter
// lists the four constants with their types; nael builds each type itself
// and accepts the declaration only if the exported type is the same.
//
//	Quot.{u}      {α : Sort u} (r : α → α → Prop) : Sort u
//	Quot.mk.{u}   {α : Sort u} (r : α → α → Prop) (a : α) : Quot r
//	Quot.lift.{u,v} {α : Sort u} {r : α → α → Prop} {β : Sort v} (f : α → β) :
//	                (∀ a b : α, r a b → f a = f b) → Quot r → β
//	Quot.ind.{u}  {α : Sort u} {r : α → α → Prop} {β : Quot r → Prop} :
//	                (∀ a : α, β (Quot.mk r a)) → ∀ q : Quot r, β q
//
// Quot.sound is an ordinary axiom. Reduction:
//
//	Quot.lift f h (Quot.mk r a) ~> f a
//	Quot.ind h (Quot.mk r a)    ~> h a

type QuotKind int

const (
	QuotType QuotKind = iota
	QuotMk
	QuotLift
	QuotInd
)

var quotNames = [...]Name{"Quot", "Quot.mk", "Quot.lift", "Quot.ind"}

// QuotDecl is one of the four built-in quotient constants.
type QuotDecl struct {
	Kind        QuotKind
	Name        Name
	LevelParams []Name
	Type        Expr
}

func (d *QuotDecl) DeclName() Name { return d.Name }

func (env *Environment) addQuot(d *QuotDecl) {
	if d.Name != quotNames[d.Kind] {
		fail("unexpected quotient constant name")
	}
	if want := 1 + btoi(d.Kind == QuotLift); len(d.LevelParams) != want {
		fail("%s should have %d universe parameters", d.Name, want)
	}
	if d.Kind == QuotType {
		env.checkEqForQuot()
	}
	expected := env.quotType(d.Kind, d.LevelParams)
	tc := env.checkHeader(d.Name, d.LevelParams, expected)
	if d.Type != expected && !tc.IsDefEq(d.Type, expected) {
		fail("%s has type\n  %s\nexpected\n  %s", d.Name, ExprString(d.Type), ExprString(expected))
	}
	env.consts[d.Name] = &ConstantInfo{Kind: KindQuot, Name: d.Name, LevelParams: d.LevelParams,
		Type: expected, Quot: d.Kind}
}

func btoi(b bool) int {
	if b {
		return 1
	}
	return 0
}

// checkEqForQuot checks that Eq is the usual equality, which Quot.lift's
// type (and Quot.sound) rely on.
func (env *Environment) checkEqForQuot() {
	eq, ok := env.Get("Eq")
	if !ok || eq.Kind != KindInductive || len(eq.LevelParams) != 1 || len(eq.Inductive.Ctors) != 1 {
		fail("quotients require the Eq inductive type")
	}
	u := NewSort(Param(eq.LevelParams[0]))
	prop := NewSort(Zero)
	// Π {α : Sort u}, α → α → Prop
	if eq.Type != NewPi("α", u, NewPi("a", NewBVar(0), NewPi("b", NewBVar(1), prop, BinderDefault), BinderDefault), BinderImplicit) {
		fail("Eq has an unexpected type")
	}
	refl, _ := env.Get(eq.Inductive.Ctors[0])
	u = NewSort(Param(refl.LevelParams[0]))
	// Π {α : Sort u} (a : α), @Eq α a a
	eqA := mkApps(NewConst("Eq", []Level{Param(refl.LevelParams[0])}), NewBVar(1), NewBVar(0), NewBVar(0))
	if refl.Type != NewPi("α", u, NewPi("a", NewBVar(0), eqA, BinderDefault), BinderImplicit) {
		fail("Eq.refl has an unexpected type")
	}
}

// quotType builds the type of a quotient constant over universe parameters lps.
func (env *Environment) quotType(k QuotKind, lps []Name) Expr {
	tc := NewTypeChecker(env, lps)
	u := Param(lps[0])
	alpha := tc.newFVar("α", NewSort(u), BinderImplicit)
	relType := mkPi([]*FVar{tc.newFVar("a", alpha, BinderDefault), tc.newFVar("b", alpha, BinderDefault)}, NewSort(Zero))
	rInfo := BinderDefault
	if k == QuotLift || k == QuotInd {
		rInfo = BinderImplicit
	}
	r := tc.newFVar("r", relType, rInfo)
	quotR := mkApps(NewConst("Quot", []Level{u}), alpha, r)
	a := tc.newFVar("a", alpha, BinderDefault)
	switch k {
	case QuotType:
		return mkPi([]*FVar{alpha, r}, NewSort(u))
	case QuotMk:
		return mkPi([]*FVar{alpha, r, a}, quotR)
	case QuotLift:
		v := Param(lps[1])
		beta := tc.newFVar("β", NewSort(v), BinderImplicit)
		f := tc.newFVar("f", mkPi([]*FVar{tc.newFVar("a", alpha, BinderDefault)}, beta), BinderDefault)
		b := tc.newFVar("b", alpha, BinderDefault)
		rab := tc.newFVar("h", mkApps(r, a, b), BinderDefault)
		fEq := mkApps(NewConst("Eq", []Level{v}), beta, NewApp(f, a), NewApp(f, b))
		sound := tc.newFVar("h", mkPi([]*FVar{a, b, rab}, fEq), BinderDefault)
		q := tc.newFVar("q", quotR, BinderDefault)
		return mkPi([]*FVar{alpha, r, beta, f, sound, q}, beta)
	default: // QuotInd
		beta := tc.newFVar("β", mkPi([]*FVar{tc.newFVar("q", quotR, BinderDefault)}, NewSort(Zero)), BinderImplicit)
		mkA := mkApps(NewConst("Quot.mk", []Level{u}), alpha, r, a)
		h := tc.newFVar("mk", mkPi([]*FVar{a}, NewApp(beta, mkA)), BinderDefault)
		q := tc.newFVar("q", quotR, BinderDefault)
		return mkPi([]*FVar{alpha, r, beta, h, q}, NewApp(beta, q))
	}
}

// reduceQuot reduces Quot.lift and Quot.ind applied to `Quot.mk r a`.
// (Lean: quot_reduce_rec.)
func (tc *TypeChecker) reduceQuot(k QuotKind, args []Expr) (Expr, bool) {
	mkPos := 5 // Quot.lift α r β f h q
	if k == QuotInd {
		mkPos = 4 // Quot.ind α r β h q
	} else if k != QuotLift {
		return nil, false
	}
	if len(args) <= mkPos {
		return nil, false
	}
	c, mkArgs := appHeadConst(tc.whnf(args[mkPos]))
	if c == nil || c.Name != "Quot.mk" || len(mkArgs) != 3 {
		return nil, false
	}
	return mkApps(NewApp(args[3], mkArgs[2]), args[mkPos+1:]...), true
}
