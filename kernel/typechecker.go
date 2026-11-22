package kernel

// TypeChecker infers types, reduces terms and decides definitional equality
// in the context of one declaration (whose universe parameters are
// levelParams). Caches are keyed by pointer and live as long as the checker.
type TypeChecker struct {
	env         *Environment
	levelParams []Name

	inferCache     map[Expr]Expr // types computed with full checking
	inferOnlyCache map[Expr]Expr // types computed without checking
	whnfCoreCache  map[Expr]Expr
	whnfCache      map[Expr]Expr
	eqvCache       map[[2]Expr]bool
}

func NewTypeChecker(env *Environment, levelParams []Name) *TypeChecker {
	return &TypeChecker{
		env:            env,
		levelParams:    levelParams,
		inferCache:     map[Expr]Expr{},
		inferOnlyCache: map[Expr]Expr{},
		whnfCoreCache:  map[Expr]Expr{},
		whnfCache:      map[Expr]Expr{},
		eqvCache:       map[[2]Expr]bool{},
	}
}

func (tc *TypeChecker) newFVar(n Name, ty Expr, bi BinderInfo) *FVar {
	tc.env.nextFVarID++
	return &FVar{exprMeta: exprMeta{hasFVar: true}, ID: tc.env.nextFVarID, Name: n, Type: ty, Info: bi}
}

// Infer type checks e and returns its type.
func (tc *TypeChecker) Infer(e Expr) Expr { return tc.infer(e, false) }

// inferType returns the type of e assuming e is already known to be well typed.
func (tc *TypeChecker) inferType(e Expr) Expr { return tc.infer(e, true) }

func (tc *TypeChecker) infer(e Expr, inferOnly bool) Expr {
	cache := tc.inferCache
	if inferOnly {
		cache = tc.inferOnlyCache
	}
	if t, ok := cache[e]; ok {
		return t
	}
	var t Expr
	switch e := e.(type) {
	case *BVar:
		fail("unexpected bound variable #%d", e.Idx)
	case *FVar:
		t = e.Type
	case *Sort:
		if !inferOnly {
			tc.checkLevel(e.Level)
		}
		t = NewSort(Succ(e.Level))
	case *Const:
		t = tc.inferConst(e, inferOnly)
	case *App:
		t = tc.inferApp(e, inferOnly)
	case *Lam:
		t = tc.inferLambda(e, inferOnly)
	case *Pi:
		t = tc.inferPi(e, inferOnly)
	case *Let:
		if !inferOnly {
			tc.ensureSort(tc.infer(e.Type, false))
			vt := tc.infer(e.Value, false)
			if !tc.IsDefEq(vt, e.Type) {
				fail("let value has type %s but is expected to have type %s", ExprString(vt), ExprString(e.Type))
			}
		}
		t = tc.infer(Instantiate(e.Body, e.Value), inferOnly) // zeta
	case *NatLit:
		t = tc.literalType("Nat")
	case *StrLit:
		t = tc.literalType("String")
	case *Proj:
		t = tc.inferProj(e, inferOnly)
	default:
		fail("unknown expression %T", e)
	}
	cache[e] = t
	return t
}

func (tc *TypeChecker) literalType(n Name) Expr {
	if _, ok := tc.env.Get(n); !ok {
		fail("literal used before %s was declared", n)
	}
	return NewConst(n, nil)
}

func (tc *TypeChecker) checkLevel(l Level) {
	for _, p := range levelParamsOf(l) {
		found := false
		for _, q := range tc.levelParams {
			found = found || p == q
		}
		if !found {
			fail("undeclared universe parameter %s", p)
		}
	}
}

func (tc *TypeChecker) inferConst(e *Const, inferOnly bool) Expr {
	info, ok := tc.env.Get(e.Name)
	if !ok {
		fail("unknown constant %s", e.Name)
	}
	if len(info.LevelParams) != len(e.Levels) {
		fail("%s expects %d universe levels, got %d", e.Name, len(info.LevelParams), len(e.Levels))
	}
	if !inferOnly {
		for _, l := range e.Levels {
			tc.checkLevel(l)
		}
	}
	return InstantiateLevelParams(info.Type, info.LevelParams, e.Levels)
}

func (tc *TypeChecker) inferApp(e *App, inferOnly bool) Expr {
	f, args := getAppArgs(e)
	ft := tc.infer(f, inferOnly)
	for _, a := range args {
		pi := tc.ensurePi(ft)
		if !inferOnly {
			at := tc.infer(a, false)
			if !tc.IsDefEq(at, pi.Type) {
				fail("application type mismatch: argument\n  %s\nhas type\n  %s\nbut is expected to have type\n  %s",
					ExprString(a), ExprString(at), ExprString(pi.Type))
			}
		}
		ft = Instantiate(pi.Body, a)
	}
	return ft
}

func (tc *TypeChecker) inferLambda(e *Lam, inferOnly bool) Expr {
	var fvs []*FVar
	var cur Expr = e
	for lam, ok := cur.(*Lam); ok; lam, ok = cur.(*Lam) {
		if !inferOnly {
			tc.ensureSort(tc.infer(lam.Type, false))
		}
		fv := tc.newFVar(lam.Name, lam.Type, lam.Info)
		fvs = append(fvs, fv)
		cur = Instantiate(lam.Body, fv)
	}
	return mkPi(fvs, tc.infer(cur, inferOnly))
}

func (tc *TypeChecker) inferPi(e *Pi, inferOnly bool) Expr {
	var levels []Level
	var cur Expr = e
	for pi, ok := cur.(*Pi); ok; pi, ok = cur.(*Pi) {
		levels = append(levels, tc.ensureSort(tc.infer(pi.Type, inferOnly)))
		cur = Instantiate(pi.Body, tc.newFVar(pi.Name, pi.Type, pi.Info))
	}
	l := tc.ensureSort(tc.infer(cur, inferOnly))
	for i := len(levels) - 1; i >= 0; i-- {
		l = IMax(levels[i], l)
	}
	return NewSort(l)
}

// inferProj computes the type of the Idx-th field of a structure value.
// Earlier fields that later field types depend on are replaced by projections.
func (tc *TypeChecker) inferProj(e *Proj, inferOnly bool) Expr {
	st := tc.whnf(tc.infer(e.Struct, inferOnly))
	head, args := appHeadConst(st)
	if head == nil || head.Name != e.StructName {
		fail("projection of non-structure value: %s", ExprString(e))
	}
	ind, ctor := tc.env.structureLike(head.Name)
	if ind == nil || len(args) != ind.Inductive.NumParams {
		fail("projection of non-structure type %s", head.Name)
	}
	isPropType := tc.isProp(st)
	t := InstantiateLevelParams(ctor.Type, ctor.LevelParams, head.Levels)
	for _, a := range args {
		t = Instantiate(tc.ensurePi(t).Body, a)
	}
	for i := 0; i < e.Idx; i++ {
		pi := tc.ensurePi(t)
		if pi.Body.meta().bvarRange > 0 && isPropType && !tc.isProp(pi.Type) {
			fail("cannot project data out of a proof: %s", ExprString(e))
		}
		t = Instantiate(pi.Body, NewProj(e.StructName, i, e.Struct))
	}
	field := tc.ensurePi(t).Type
	if isPropType && !tc.isProp(field) {
		fail("cannot project data out of a proof: %s", ExprString(e))
	}
	return field
}

// structureLike returns the inductive and its constructor if n is a
// non-recursive inductive with one constructor and no indices.
func (env *Environment) structureLike(n Name) (ind, ctor *ConstantInfo) {
	ind, ok := env.Get(n)
	if !ok || ind.Kind != KindInductive {
		return nil, nil
	}
	i := ind.Inductive
	if len(i.Ctors) != 1 || i.NumIndices != 0 || i.IsRec {
		return nil, nil
	}
	ctor, _ = env.Get(i.Ctors[0])
	return ind, ctor
}

func (tc *TypeChecker) ensureSort(t Expr) Level {
	if s, ok := t.(*Sort); ok {
		return s.Level
	}
	if s, ok := tc.whnf(t).(*Sort); ok {
		return s.Level
	}
	fail("type expected, got %s", ExprString(t))
	return nil
}

func (tc *TypeChecker) ensurePi(t Expr) *Pi {
	if p, ok := t.(*Pi); ok {
		return p
	}
	if p, ok := tc.whnf(t).(*Pi); ok {
		return p
	}
	fail("function expected, got %s", ExprString(t))
	return nil
}

// isProp reports whether the type t is a proposition (t : Prop).
func (tc *TypeChecker) isProp(t Expr) bool {
	s, ok := tc.whnf(tc.inferType(t)).(*Sort)
	return ok && isZeroLevel(simplify(s.Level))
}
