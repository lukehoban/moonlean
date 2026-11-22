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
		if _, isLam := f.(*Lam); isLam {
			r = tc.whnfCore(beta(f, args))
		} else if v, ok := tc.reduceRec(f, args); ok {
			r = tc.whnfCore(v)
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
	v := tc.env.instantiate(info, c, true)
	return mkApps(v, args...), true
}

// reduceProj reduces `(C params fields).i` to the i-th field.
func (tc *TypeChecker) reduceProj(p *Proj) (Expr, bool) {
	s := tc.whnf(p.Struct)
	if lit, ok := s.(*StrLit); ok {
		s = tc.whnf(strLitToCtor(lit))
	}
	c, args := appHeadConst(s)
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
// application computes by the matching recursor rule. Quot.lift and Quot.ind
// reduce on Quot.mk in the same way.
func (tc *TypeChecker) reduceRec(f Expr, args []Expr) (Expr, bool) {
	c, ok := f.(*Const)
	if !ok {
		return nil, false
	}
	info, ok := tc.env.Get(c.Name)
	if ok && info.Kind == KindQuot {
		return tc.reduceQuot(info.Quot, args)
	}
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
	} else if s, ok := major.(*StrLit); ok {
		major = tc.whnf(strLitToCtor(s))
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

// strLitToCtor expands a string literal into `String.ofList [Char.ofNat c, ...]`
// with one Nat literal per Unicode code point. (Lean: string_lit_to_constructor.)
func strLitToCtor(s *StrLit) Expr {
	char := NewConst("Char", nil)
	cons := NewApp(NewConst("List.cons", []Level{Zero}), char)
	r := NewApp(NewConst("List.nil", []Level{Zero}), char)
	cs := []rune(s.Val)
	for i := len(cs) - 1; i >= 0; i-- {
		r = mkApps(cons, NewApp(NewConst("Char.ofNat", nil), NewNatLit(big.NewInt(int64(cs[i])))), r)
	}
	return NewApp(NewConst("String.ofList", nil), r)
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

// maxNatExp bounds exponents and shift amounts, so a single step cannot
// produce an enormous number.
const maxNatExp = 1 << 24

// natArith maps binary Nat operations to their implementation on literals.
// A nil result means "do not reduce".
var natArith = map[Name]func(a, b *big.Int) *big.Int{
	"Nat.add": func(a, b *big.Int) *big.Int { return new(big.Int).Add(a, b) },
	"Nat.sub": func(a, b *big.Int) *big.Int {
		if a.Cmp(b) < 0 {
			return new(big.Int)
		}
		return new(big.Int).Sub(a, b)
	},
	"Nat.mul": func(a, b *big.Int) *big.Int { return new(big.Int).Mul(a, b) },
	"Nat.div": func(a, b *big.Int) *big.Int {
		if b.Sign() == 0 {
			return new(big.Int)
		}
		return new(big.Int).Quo(a, b)
	},
	"Nat.mod": func(a, b *big.Int) *big.Int {
		if b.Sign() == 0 {
			return a
		}
		return new(big.Int).Rem(a, b)
	},
	"Nat.gcd":  func(a, b *big.Int) *big.Int { return new(big.Int).GCD(nil, nil, a, b) },
	"Nat.land": func(a, b *big.Int) *big.Int { return new(big.Int).And(a, b) },
	"Nat.lor":  func(a, b *big.Int) *big.Int { return new(big.Int).Or(a, b) },
	"Nat.xor":  func(a, b *big.Int) *big.Int { return new(big.Int).Xor(a, b) },
	"Nat.pow": func(a, b *big.Int) *big.Int {
		if b.Cmp(big.NewInt(maxNatExp)) >= 0 {
			return nil
		}
		return new(big.Int).Exp(a, b, nil)
	},
	"Nat.shiftLeft": func(a, b *big.Int) *big.Int {
		if b.Cmp(big.NewInt(maxNatExp)) >= 0 {
			return nil
		}
		return new(big.Int).Lsh(a, uint(b.Uint64()))
	},
	"Nat.shiftRight": func(a, b *big.Int) *big.Int {
		if b.Cmp(big.NewInt(maxNatExp)) >= 0 {
			return new(big.Int)
		}
		return new(big.Int).Rsh(a, uint(b.Uint64()))
	},
}

// natCompare maps binary Nat predicates (returning Bool) to their meaning.
var natCompare = map[Name]func(a, b *big.Int) bool{
	"Nat.beq": func(a, b *big.Int) bool { return a.Cmp(b) == 0 },
	"Nat.ble": func(a, b *big.Int) bool { return a.Cmp(b) <= 0 },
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
		if a, ok := tc.whnfNatLit(args[0]); ok {
			return NewNatLit(new(big.Int).Add(a.Val, big.NewInt(1))), true
		}
	case len(args) == 1 && c.Name == "Nat.log2":
		if a, ok := tc.whnfNatLit(args[0]); ok {
			return NewNatLit(big.NewInt(int64(max(a.Val.BitLen()-1, 0)))), true
		}
	case len(args) == 2:
		arith, isArith := natArith[c.Name]
		cmp, isCmp := natCompare[c.Name]
		if !isArith && !isCmp {
			return nil, false
		}
		a, ok1 := tc.whnfNatLit(args[0])
		b, ok2 := tc.whnfNatLit(args[1])
		switch {
		case !ok1 || !ok2:
		case isCmp:
			return boolConst(cmp(a.Val, b.Val)), true
		default:
			if v := arith(a.Val, b.Val); v != nil {
				return NewNatLit(v), true
			}
		}
	}
	return nil, false
}

// whnfNatLit reduces e to a literal; like Lean, it accepts Nat.zero as 0.
func (tc *TypeChecker) whnfNatLit(e Expr) (*NatLit, bool) {
	switch e := tc.whnf(e).(type) {
	case *NatLit:
		return e, true
	case *Const:
		if e.Name == "Nat.zero" {
			return NewNatLit(new(big.Int)).(*NatLit), true
		}
	}
	return nil, false
}
