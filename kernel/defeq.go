package kernel

// IsDefEq decides whether t and s are definitionally equal.
// (Lean: type_checker::is_def_eq_core.)
func (tc *TypeChecker) IsDefEq(t, s Expr) bool {
	if r, ok := tc.quickIsDefEq(t, s); ok {
		return r
	}
	key := [2]Expr{t, s}
	if r, ok := tc.eqvCache[key]; ok {
		return r
	}
	r := tc.isDefEqCore(t, s)
	tc.eqvCache[key] = r
	return r
}

// quickIsDefEq handles cases that need no reduction. ok=false means undecided.
func (tc *TypeChecker) quickIsDefEq(t, s Expr) (r, ok bool) {
	if t == s { // hash-consed: pointer equality is structural equality
		return true, true
	}
	switch t := t.(type) {
	case *Sort:
		if s, isSort := s.(*Sort); isSort {
			return LevelEquiv(t.Level, s.Level), true
		}
	case *Lam:
		if _, isLam := s.(*Lam); isLam {
			return isDefEqBinders[*Lam](tc, t, s), true
		}
	case *Pi:
		if _, isPi := s.(*Pi); isPi {
			return isDefEqBinders[*Pi](tc, t, s), true
		}
	case *NatLit:
		if s, isLit := s.(*NatLit); isLit {
			return t.Val.Cmp(s.Val) == 0, true
		}
	case *StrLit:
		if s, isLit := s.(*StrLit); isLit {
			return t.Val == s.Val, true
		}
	}
	return false, false
}

// isDefEqBinders compares two lambdas (or two Pis) binder by binder, opening
// all binders with a single substitution at the end. Binder types that are
// identical before instantiation need not be compared.
func isDefEqBinders[B binder](tc *TypeChecker, t, s Expr) bool {
	var subst []Expr
	for {
		tb, ok1 := t.(B)
		sb, ok2 := s.(B)
		if !ok1 || !ok2 {
			return tc.IsDefEq(instantiateRev(t, subst), instantiateRev(s, subst))
		}
		bt, bs := tb.binding(), sb.binding()
		ty := instantiateRev(bt.Type, subst)
		if bt.Type != bs.Type && !tc.IsDefEq(ty, instantiateRev(bs.Type, subst)) {
			return false
		}
		subst = append(subst, tc.newFVar(bt.Name, ty, bt.Info))
		t, s = bt.Body, bs.Body
	}
}

// isDefEqCore is the slow path: reduce both sides step by step and compare.
func (tc *TypeChecker) isDefEqCore(t, s Expr) bool {
	t, s = tc.whnfCore(t), tc.whnfCore(s)
	if r, ok := tc.quickIsDefEq(t, s); ok {
		return r
	}
	// Proof irrelevance: any two proofs of the same proposition are equal.
	if r, ok := tc.isDefEqProofIrrel(t, s); ok {
		return r
	}
	if r, ok := tc.isDefEqNat(t, s); ok {
		return r
	}
	return tc.lazyDeltaReduction(t, s)
}

func (tc *TypeChecker) isDefEqProofIrrel(t, s Expr) (r, ok bool) {
	tt := tc.inferType(t)
	if !tc.isProp(tt) {
		return false, false
	}
	return tc.IsDefEq(tt, tc.inferType(s)), true
}

// lazyDeltaReduction unfolds definitions step by step, always unfolding the
// side with the greater definitional height first, until the two sides are
// decided equal or neither can be unfolded further.
func (tc *TypeChecker) lazyDeltaReduction(t, s Expr) bool {
	for {
		if r, ok := tc.isDefEqNat(t, s); ok {
			return r
		}
		// Like Lean, only evaluate closed Nat terms here: with free variables,
		// evaluating e.g. the argument of `Nat.succ` could recurse very deeply.
		if !t.meta().hasFVar && !s.meta().hasFVar {
			if v, ok := tc.reduceNat(t); ok {
				return tc.IsDefEq(v, s)
			}
			if v, ok := tc.reduceNat(s); ok {
				return tc.IsDefEq(t, v)
			}
		}
		dt, ds := tc.deltaInfo(t), tc.deltaInfo(s)
		switch {
		case dt == nil && ds == nil:
			return tc.isDefEqUnfolded(t, s)
		case ds == nil || (dt != nil && dt.Hints.rank() > ds.Hints.rank()):
			t = tc.unfold(t)
		case dt == nil || ds.Hints.rank() > dt.Hints.rank():
			s = tc.unfold(s)
		default:
			// Same height. If it is the same definition, try the arguments first.
			if dt == ds {
				tc1, targs := appHeadConst(t)
				sc1, sargs := appHeadConst(s)
				if levelsEqual(tc1.Levels, sc1.Levels) && tc.isDefEqArgs(targs, sargs) {
					return true
				}
			}
			t, s = tc.unfold(t), tc.unfold(s)
		}
		if r, ok := tc.quickIsDefEq(t, s); ok {
			return r
		}
	}
}

// isDefEqUnfolded compares two terms in whnf whose heads cannot be unfolded.
func (tc *TypeChecker) isDefEqUnfolded(t, s Expr) bool {
	if r, ok := tc.isDefEqNat(t, s); ok {
		return r
	}
	switch t := t.(type) {
	case *Const:
		if s, ok := s.(*Const); ok && t.Name == s.Name && levelsEqual(t.Levels, s.Levels) {
			return true
		}
	case *FVar:
		if s, ok := s.(*FVar); ok && t.ID == s.ID {
			return true
		}
	case *Proj:
		if s, ok := s.(*Proj); ok && t.Idx == s.Idx && tc.IsDefEq(t.Struct, s.Struct) {
			return true
		}
	}
	return tc.isDefEqApp(t, s) ||
		tc.tryEtaExpansion(t, s) || tc.tryEtaExpansion(s, t) ||
		tc.tryEtaStruct(t, s) || tc.tryEtaStruct(s, t) ||
		tc.tryStrLitExpansion(t, s) || tc.tryStrLitExpansion(s, t) ||
		tc.isDefEqUnitLike(t, s)
}

// tryStrLitExpansion: "abc" =?= String.ofList l  becomes
// String.ofList [Char.ofNat 97, ...] =?= String.ofList l.
func (tc *TypeChecker) tryStrLitExpansion(t, s Expr) bool {
	lit, ok := t.(*StrLit)
	if !ok {
		return false
	}
	if a, ok := s.(*App); !ok || a.Fn != NewConst("String.ofList", nil) {
		return false
	}
	return tc.IsDefEq(tc.whnf(strLitToCtor(lit)), s)
}

func (tc *TypeChecker) unfold(e Expr) Expr {
	v, _ := tc.unfoldDefinition(e)
	return tc.whnfCore(v)
}

func (tc *TypeChecker) isDefEqArgs(as, bs []Expr) bool {
	if len(as) != len(bs) {
		return false
	}
	for i := range as {
		if !tc.IsDefEq(as[i], bs[i]) {
			return false
		}
	}
	return true
}

func (tc *TypeChecker) isDefEqApp(t, s Expr) bool {
	if _, ok := t.(*App); !ok {
		return false
	}
	if _, ok := s.(*App); !ok {
		return false
	}
	tf, targs := getAppArgs(t)
	sf, sargs := getAppArgs(s)
	return len(targs) == len(sargs) && tc.IsDefEq(tf, sf) && tc.isDefEqArgs(targs, sargs)
}

// tryEtaExpansion: (fun x => b) =?= s  becomes  (fun x => b) =?= (fun x => s x).
func (tc *TypeChecker) tryEtaExpansion(t, s Expr) bool {
	lam, ok := t.(*Lam)
	if !ok {
		return false
	}
	if _, ok := s.(*Lam); ok {
		return false
	}
	pi, ok := tc.whnf(tc.inferType(s)).(*Pi)
	if !ok {
		return false
	}
	return tc.IsDefEq(lam, NewLam(pi.Name, pi.Type, NewApp(s, NewBVar(0)), pi.Info))
}

// tryEtaStruct: s =?= C params f1 ... fn  becomes  s.i =?= fi for each field.
func (tc *TypeChecker) tryEtaStruct(t, s Expr) bool {
	c, args := appHeadConst(s)
	if c == nil {
		return false
	}
	info, ok := tc.env.Get(c.Name)
	if !ok || info.Kind != KindConstructor {
		return false
	}
	ind, _ := tc.env.structureLike(info.Ctor.Inductive)
	if ind == nil || len(args) != info.Ctor.NumParams+info.Ctor.NumFields {
		return false
	}
	if !tc.IsDefEq(tc.inferType(t), tc.inferType(s)) {
		return false
	}
	for i := 0; i < info.Ctor.NumFields; i++ {
		if !tc.IsDefEq(NewProj(ind.Name, i, t), args[info.Ctor.NumParams+i]) {
			return false
		}
	}
	return true
}

// isDefEqUnitLike: all values of a structure with no fields are equal.
func (tc *TypeChecker) isDefEqUnitLike(t, s Expr) bool {
	tt := tc.whnf(tc.inferType(t))
	head, _ := appHeadConst(tt)
	if head == nil {
		return false
	}
	_, ctor := tc.env.structureLike(head.Name)
	if ctor == nil || ctor.Ctor.NumFields != 0 {
		return false
	}
	return tc.IsDefEq(tt, tc.inferType(s))
}

// isDefEqNat relates literals to Nat.zero / Nat.succ: 0 =?= Nat.zero and
// n+1 =?= Nat.succ m (as n =?= m).
func (tc *TypeChecker) isDefEqNat(t, s Expr) (r, ok bool) {
	if pt, ps := natPred(t), natPred(s); pt != nil && ps != nil {
		return tc.IsDefEq(pt, ps), true
	}
	if isNatZero(t) && isNatZero(s) {
		return true, true
	}
	return false, false
}

// natPred returns n for a literal n+1 or for `Nat.succ n`.
func natPred(e Expr) Expr {
	if n, ok := e.(*NatLit); ok && n.Val.Sign() > 0 {
		return natLitToCtor(n).(*App).Arg
	}
	if a, ok := e.(*App); ok {
		if c, ok := a.Fn.(*Const); ok && c.Name == "Nat.succ" {
			return a.Arg
		}
	}
	return nil
}

func isNatZero(e Expr) bool {
	if n, ok := e.(*NatLit); ok {
		return n.Val.Sign() == 0
	}
	c, ok := e.(*Const)
	return ok && c.Name == "Nat.zero"
}
