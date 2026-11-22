package kernel

import "math/big"

// whnfCore reduces e to weak head normal form using beta, zeta (let),
// projection and recursor (iota) reduction, but without unfolding definitions.
func (tc *TypeChecker) whnfCore(e Expr) Expr {
	switch e.(type) {
	case *App, *Let, *Proj:
	default:
		return e
	}
	if r, ok := tc.whnfCoreCache[e]; ok {
		return r
	}
	r := e
	switch e := e.(type) {
	case *Let:
		r = tc.whnfCore(Instantiate(e.Body, e.Value))
	case *Proj:
		if v, ok := tc.reduceProj(e); ok {
			r = tc.whnfCore(v)
		}
	case *App:
		f0, args := getAppArgs(e)
		f := tc.whnfCore(f0)
		if lam, ok := f.(*Lam); ok {
			// beta: consume as many arguments as there are lambdas
			i := 0
			var body Expr = lam
			for l, ok := body.(*Lam); ok && i < len(args); l, ok = body.(*Lam) {
				body = Instantiate(l.Body, args[i])
				i++
			}
			r = tc.whnfCore(mkApps(body, args[i:]...))
		} else if c, ok := f.(*Const); ok {
			if v, ok := tc.reduceRec(c, args); ok {
				r = tc.whnfCore(v)
			} else if f != f0 {
				r = mkApps(f, args...)
			}
		} else if f != f0 {
			r = mkApps(f, args...)
		}
	}
	tc.whnfCoreCache[e] = r
	return r
}

// whnf reduces e to weak head normal form, unfolding definitions as needed.
func (tc *TypeChecker) whnf(e Expr) Expr {
	switch e.(type) {
	case *Sort, *Pi, *Lam, *NatLit, *StrLit, *FVar:
		return e
	}
	if r, ok := tc.whnfCache[e]; ok {
		return r
	}
	r := e
	for {
		r = tc.whnfCore(r)
		if v, ok := tc.reduceNat(r); ok {
			r = v
			break
		}
		v, ok := tc.unfoldDefinition(r)
		if !ok {
			break
		}
		r = v
	}
	tc.whnfCache[e] = r
	return r
}

// deltaInfo returns the definition at the head of e, if it can be unfolded.
func (tc *TypeChecker) deltaInfo(e Expr) *ConstantInfo {
	c, _ := appHeadConst(e)
	if c == nil {
		return nil
	}
	info, ok := tc.env.Get(c.Name)
	if !ok || !info.unfoldable() || len(info.LevelParams) != len(c.Levels) {
		return nil
	}
	return info
}

// unfoldDefinition replaces the head constant of e by its definition (delta).
func (tc *TypeChecker) unfoldDefinition(e Expr) (Expr, bool) {
	info := tc.deltaInfo(e)
	if info == nil {
		return nil, false
	}
	c, args := appHeadConst(e)
	v := InstantiateLevelParams(info.Value, info.LevelParams, c.Levels)
	return mkApps(v, args...), true
}

// reduceProj reduces `(C params fields).i` to the i-th field.
func (tc *TypeChecker) reduceProj(p *Proj) (Expr, bool) {
	c, args := appHeadConst(tc.whnf(p.Struct))
	if c == nil {
		return nil, false
	}
	info, ok := tc.env.Get(c.Name)
	if !ok || info.Kind != KindConstructor {
		return nil, false
	}
	i := info.Ctor.NumParams + p.Idx
	if i >= len(args) {
		return nil, false
	}
	return args[i], true
}

// reduceRec performs iota reduction: a recursor applied to a constructor
// application computes by the matching recursor rule.
func (tc *TypeChecker) reduceRec(c *Const, args []Expr) (Expr, bool) {
	info, ok := tc.env.Get(c.Name)
	if !ok || info.Kind != KindRecursor || len(info.LevelParams) != len(c.Levels) {
		return nil, false
	}
	rec := info.Rec
	majorIdx := rec.NumParams + rec.NumMotives + rec.NumMinors + rec.NumIndices
	if majorIdx >= len(args) {
		return nil, false
	}
	major := args[majorIdx]
	if rec.K {
		major = tc.toCtorWhenK(rec, major)
	}
	major = tc.whnf(major)
	if n, ok := major.(*NatLit); ok {
		major = natLitToCtor(n)
	} else {
		major = tc.toCtorWhenStructure(rec.Inductive, major)
	}
	ctor, ctorArgs := appHeadConst(major)
	if ctor == nil {
		return nil, false
	}
	for _, rule := range rec.Rules {
		if rule.Ctor != ctor.Name {
			continue
		}
		if len(ctorArgs) < rule.NumFields {
			return nil, false
		}
		rhs := InstantiateLevelParams(rule.RHS, info.LevelParams, c.Levels)
		rhs = mkApps(rhs, args[:rec.NumParams+rec.NumMotives+rec.NumMinors]...)
		rhs = mkApps(rhs, ctorArgs[len(ctorArgs)-rule.NumFields:]...)
		return mkApps(rhs, args[majorIdx+1:]...), true
	}
	return nil, false
}

// toCtorWhenK: for K-like inductives (e.g. Eq), any major premise whose type
// matches the unique constructor's type can be treated as that constructor.
func (tc *TypeChecker) toCtorWhenK(rec *RecursorInfo, major Expr) Expr {
	ty := tc.whnf(tc.inferType(major))
	head, args := appHeadConst(ty)
	if head == nil || head.Name != rec.Inductive {
		return major
	}
	ind, _ := tc.env.Get(rec.Inductive)
	ctor := mkApps(NewConst(ind.Inductive.Ctors[0], head.Levels), args[:rec.NumParams]...)
	if !tc.IsDefEq(ty, tc.inferType(ctor)) {
		return major
	}
	return ctor
}

// toCtorWhenStructure eta-expands a value of a structure type into
// `C params (x.1) ... (x.n)` so that the recursor can reduce on it.
func (tc *TypeChecker) toCtorWhenStructure(indName Name, e Expr) Expr {
	ind, ctor := tc.env.structureLike(indName)
	if ind == nil {
		return e
	}
	if c, _ := appHeadConst(e); c != nil {
		if info, ok := tc.env.Get(c.Name); ok && info.Kind == KindConstructor {
			return e
		}
	}
	ty := tc.whnf(tc.inferType(e))
	head, args := appHeadConst(ty)
	if head == nil || head.Name != indName || tc.isProp(ty) {
		return e
	}
	r := mkApps(NewConst(ctor.Name, head.Levels), args...)
	for i := 0; i < ctor.Ctor.NumFields; i++ {
		r = NewApp(r, NewProj(indName, i, e))
	}
	return r
}

// ---------------------------------------------------------------------------
// Nat literals. Arithmetic on literals is computed directly instead of by
// unfolding the unary definitions (as the Lean kernel does with GMP).

func natLitToCtor(n *NatLit) Expr {
	if n.Val.Sign() == 0 {
		return NewConst("Nat.zero", nil)
	}
	return NewApp(NewConst("Nat.succ", nil), NewNatLit(new(big.Int).Sub(n.Val, big.NewInt(1))))
}

func boolConst(b bool) Expr {
	if b {
		return NewConst("Bool.true", nil)
	}
	return NewConst("Bool.false", nil)
}

var natBinOps = map[Name]func(a, b *big.Int) (Expr, bool){
	"Nat.add": func(a, b *big.Int) (Expr, bool) { return NewNatLit(new(big.Int).Add(a, b)), true },
	"Nat.sub": func(a, b *big.Int) (Expr, bool) {
		r := new(big.Int).Sub(a, b)
		if r.Sign() < 0 {
			r.SetInt64(0)
		}
		return NewNatLit(r), true
	},
	"Nat.mul": func(a, b *big.Int) (Expr, bool) { return NewNatLit(new(big.Int).Mul(a, b)), true },
	"Nat.div": func(a, b *big.Int) (Expr, bool) {
		if b.Sign() == 0 {
			return NewNatLit(new(big.Int)), true
		}
		return NewNatLit(new(big.Int).Quo(a, b)), true
	},
	"Nat.mod": func(a, b *big.Int) (Expr, bool) {
		if b.Sign() == 0 {
			return NewNatLit(a), true
		}
		return NewNatLit(new(big.Int).Rem(a, b)), true
	},
	"Nat.gcd": func(a, b *big.Int) (Expr, bool) { return NewNatLit(new(big.Int).GCD(nil, nil, a, b)), true },
	"Nat.pow": func(a, b *big.Int) (Expr, bool) {
		if b.BitLen() > 24 {
			return nil, false
		}
		return NewNatLit(new(big.Int).Exp(a, b, nil)), true
	},
	"Nat.land": func(a, b *big.Int) (Expr, bool) { return NewNatLit(new(big.Int).And(a, b)), true },
	"Nat.lor":  func(a, b *big.Int) (Expr, bool) { return NewNatLit(new(big.Int).Or(a, b)), true },
	"Nat.xor":  func(a, b *big.Int) (Expr, bool) { return NewNatLit(new(big.Int).Xor(a, b)), true },
	"Nat.shiftLeft": func(a, b *big.Int) (Expr, bool) {
		if b.BitLen() > 24 {
			return nil, false
		}
		return NewNatLit(new(big.Int).Lsh(a, uint(b.Uint64()))), true
	},
	"Nat.shiftRight": func(a, b *big.Int) (Expr, bool) {
		if b.BitLen() > 24 {
			return NewNatLit(new(big.Int)), true
		}
		return NewNatLit(new(big.Int).Rsh(a, uint(b.Uint64()))), true
	},
	"Nat.beq": func(a, b *big.Int) (Expr, bool) { return boolConst(a.Cmp(b) == 0), true },
	"Nat.ble": func(a, b *big.Int) (Expr, bool) { return boolConst(a.Cmp(b) <= 0), true },
}

// reduceNat evaluates Nat.succ and binary Nat operations on literals.
func (tc *TypeChecker) reduceNat(e Expr) (Expr, bool) {
	c, args := appHeadConst(e)
	if c == nil || len(c.Levels) != 0 {
		return nil, false
	}
	if _, ok := tc.env.Get("Nat"); !ok {
		return nil, false
	}
	switch {
	case len(args) == 1 && c.Name == "Nat.succ":
		if a, ok := tc.whnf(args[0]).(*NatLit); ok {
			return NewNatLit(new(big.Int).Add(a.Val, big.NewInt(1))), true
		}
	case len(args) == 1 && c.Name == "Nat.log2":
		if a, ok := tc.whnf(args[0]).(*NatLit); ok {
			return NewNatLit(big.NewInt(int64(max(a.Val.BitLen()-1, 0)))), true
		}
	case len(args) == 2:
		op, ok := natBinOps[c.Name]
		if !ok {
			return nil, false
		}
		a, ok1 := tc.whnf(args[0]).(*NatLit)
		b, ok2 := tc.whnf(args[1]).(*NatLit)
		if ok1 && ok2 {
			return op(a.Val, b.Val)
		}
	}
	return nil, false
}
