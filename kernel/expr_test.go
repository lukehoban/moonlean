package kernel

import (
	"math/big"
	"testing"
)

func TestHashConsing(t *testing.T) {
	nat := NewConst("Nat", nil)
	mk := func(x Name) Expr {
		return NewLam(x, nat, NewApp(NewConst("Nat.succ", nil), NewBVar(0)), BinderDefault)
	}
	if mk("x") != mk("x") {
		t.Error("structurally equal terms are not shared")
	}
	if mk("x") != mk("y") {
		t.Error("alpha-equivalent terms are not shared")
	}
	if NewNatLit(big.NewInt(5)) != NewNatLit(big.NewInt(5)) {
		t.Error("equal literals are not shared")
	}
	if NewConst("List", []Level{Succ(Zero)}) == NewConst("List", []Level{Zero}) {
		t.Error("constants with different levels are shared")
	}
	if NewLam("x", nat, NewBVar(0), BinderDefault) == NewPi("x", nat, NewBVar(0), BinderDefault) {
		t.Error("lambda and pi are shared")
	}
}

func TestInstantiateRevAbstract(t *testing.T) {
	env := NewEnvironment()
	tc := NewTypeChecker(env, nil)
	nat := NewConst("Nat", nil)
	x, y := tc.newFVar("x", nat, BinderDefault), tc.newFVar("y", nat, BinderDefault)
	f := NewConst("f", nil)
	// fun z => f x y z  abstracted over [x, y] is  fun z => f #2 #1 #0
	e := NewLam("z", nat, NewApp(NewApp(NewApp(f, x), y), NewBVar(0)), BinderDefault)
	abs := abstractFVars(e, []*FVar{x, y})
	want := NewLam("z", nat, NewApp(NewApp(NewApp(f, NewBVar(2)), NewBVar(1)), NewBVar(0)), BinderDefault)
	if abs != want {
		t.Fatalf("abstractFVars = %s", ExprString(abs))
	}
	if back := instantiateRev(abs, []Expr{x, y}); back != e {
		t.Fatalf("instantiateRev = %s", ExprString(back))
	}
	// Variables beyond the substitution are shifted down.
	if r := instantiateRev(NewBVar(3), []Expr{x, y}); r != NewBVar(1) {
		t.Fatalf("instantiateRev shifted to %s", ExprString(r))
	}
}

func TestExprStringBinderNames(t *testing.T) {
	nat := NewConst("Nat", nil)
	e := NewPi("n", nat, NewApp(NewApp(NewConst("Eq", nil), NewBVar(0)), NewBVar(1)), BinderDefault)
	if got, want := ExprString(e), "((n : Nat) → (Eq n #1))"; got != want {
		t.Errorf("got %q, want %q", got, want)
	}
}
