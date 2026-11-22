package kernel

// TypeChecker infers types, reduces terms and decides definitional equality
// in the context of one declaration (whose universe parameters are
// levelParams). Caches are keyed by pointer, which (thanks to hash-consing)
// means by structure, and live as long as the checker.
type TypeChecker struct {
	env         *Environment
	levelParams []Name

	inferCache     map[Expr]Expr // types computed with full checking
	inferOnlyCache map[Expr]Expr // types computed without checking
	whnfCoreCache  map[Expr]Expr
	whnfCache      map[Expr]Expr
	eqvCache       map[[2]Expr]bool // results of IsDefEq, both successes and failures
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
		t = tc.inferLet(e, inferOnly)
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
	return tc.env.instantiate(info, e, false)
}

// inferApp infers `f a1 ... an`, checking each argument against the
// expected domain unless inferOnly. (Lean: infer_app.)
func (tc *TypeChecker) inferApp(e *App, inferOnly bool) Expr {
	f, args := getAppArgs(e)
	var check func(a, dom Expr)
	if !inferOnly {
		check = func(a, dom Expr) {
			if at := tc.infer(a, false); !tc.IsDefEq(at, dom) {
				fail("application type mismatch: argument\n  %s\nhas type\n  %s\nbut is expected to have type\n  %s",
					ExprString(a), ExprString(at), ExprString(dom))
			}
		}
	}
	return tc.instantiatePis(tc.infer(f, inferOnly), args, check)
}

// instantiatePis instantiates the leading Pi binders of t with args, calling
// check (if non-nil) on each argument and its expected type. Consecutive Pis
// are consumed syntactically and substituted together; whnf is only used
// when t is not already a Pi.
func (tc *TypeChecker) instantiatePis(t Expr, args []Expr, check func(a, dom Expr)) Expr {
	j := 0 // t's loose bound variables refer to args[j:i]
	for i, a := range args {
		pi, ok := t.(*Pi)
		if !ok {
			t, j = instantiateRev(t, args[j:i]), i
			pi = tc.ensurePi(t)
		}
		if check != nil {
			check(a, instantiateRev(pi.Type, args[j:i]))
		}
		t = pi.Body
	}
	return instantiateRev(t, args[j:])
}

func (tc *TypeChecker) inferLet(e *Let, inferOnly bool) Expr {
	if !inferOnly {
		tc.ensureSort(tc.infer(e.Type, false))
		if vt := tc.infer(e.Value, false); !tc.IsDefEq(vt, e.Type) {
			fail("let value has type %s but is expected to have type %s", ExprString(vt), ExprString(e.Type))
		}
	}
	return tc.infer(Instantiate(e.Body, e.Value), inferOnly) // zeta
}

// openBinders opens the leading binders of e of type B (Lam or Pi), calling
// visit on each binder's (instantiated) type, and returns the new free
// variables and the instantiated body.
func openBinders[B binder](tc *TypeChecker, e Expr, visit func(ty Expr)) ([]*FVar, Expr) {
	var fvs []*FVar
	var subst []Expr
	for {
		b, ok := e.(B)
		if !ok {
			return fvs, instantiateRev(e, subst)
		}
		bb := b.binding()
		ty := instantiateRev(bb.Type, subst)
		visit(ty)
		fv := tc.newFVar(bb.Name, ty, bb.Info)
		fvs, subst = append(fvs, fv), append(subst, fv)
		e = bb.Body
	}
}

func (tc *TypeChecker) inferLambda(e *Lam, inferOnly bool) Expr {
	fvs, body := openBinders[*Lam](tc, e, func(ty Expr) {
		if !inferOnly {
			tc.ensureSort(tc.infer(ty, false))
		}
	})
	return mkPi(fvs, tc.infer(body, inferOnly))
}

func (tc *TypeChecker) inferPi(e *Pi, inferOnly bool) Expr {
	var levels []Level
	_, body := openBinders[*Pi](tc, e, func(ty Expr) {
		levels = append(levels, tc.ensureSort(tc.infer(ty, inferOnly)))
	})
	l := tc.ensureSort(tc.infer(body, inferOnly))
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
	t = tc.instantiatePis(t, args, nil)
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
