package kernel_test

import (
	"math/big"
	"os"
	"strings"
	"testing"

	"github.com/lukehoban/nael/export"
	k "github.com/lukehoban/nael/kernel"
)

func loadDecls(t *testing.T) []k.Declaration { return loadExport(t, "basic.ndjson") }

func loadEnv(t *testing.T) *k.Environment { return envOf(t, loadDecls(t)) }

// loadExport parses an export from tests/lean.
func loadExport(t *testing.T, file string) []k.Declaration {
	t.Helper()
	f, err := os.Open("../tests/lean/" + file)
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	decls, err := export.Parse(f)
	if err != nil {
		t.Fatal(err)
	}
	return decls
}

func envOf(t *testing.T, decls []k.Declaration) *k.Environment {
	t.Helper()
	env := k.NewEnvironment()
	for _, d := range decls {
		if err := env.Add(d); err != nil {
			t.Fatal(err)
		}
	}
	return env
}

func TestBasicExport(t *testing.T) {
	env := loadEnv(t)
	for i := 1; i <= 10; i++ {
		n := k.Name("test" + string(rune('0'+i/10)) + string(rune('0'+i%10)))
		if _, ok := env.Get(n); !ok {
			t.Errorf("%s missing", n)
		}
	}
}

// Expression helpers. bv(i) is the de Bruijn index i.
var (
	prop  = k.NewSort(k.Zero)
	one   = k.Succ(k.Zero)
	nat   = k.NewConst("Nat", nil)
	bv    = k.NewBVar
	pi    = func(n k.Name, ty, body k.Expr) k.Expr { return k.NewPi(n, ty, body, k.BinderDefault) }
	lam   = func(n k.Name, ty, body k.Expr) k.Expr { return k.NewLam(n, ty, body, k.BinderDefault) }
	natLt = func(n int64) k.Expr { return k.NewNatLit(big.NewInt(n)) }
)

func apps(f k.Expr, args ...k.Expr) k.Expr {
	for _, a := range args {
		f = k.NewApp(f, a)
	}
	return f
}

func eqNat(a, b k.Expr) k.Expr { return apps(k.NewConst("Eq", []k.Level{one}), nat, a, b) }
func reflNat(a k.Expr) k.Expr  { return apps(k.NewConst("Eq.refl", []k.Level{one}), nat, a) }
func ofNat(n int64) k.Expr {
	return apps(k.NewConst("OfNat.ofNat", []k.Level{k.Zero}), nat, natLt(n), apps(k.NewConst("instOfNatNat", nil), natLt(n)))
}
func add(a, b k.Expr) k.Expr {
	inst := apps(k.NewConst("instHAdd", []k.Level{k.Zero}), nat, k.NewConst("instAddNat", nil))
	return apps(k.NewConst("HAdd.hAdd", []k.Level{k.Zero, k.Zero, k.Zero}), nat, nat, nat, inst, a, b)
}

func TestAccepts(t *testing.T) {
	env := loadEnv(t)
	good := []k.Declaration{
		// 2 + 2 = 4 by computation on literals
		&k.TheoremDecl{Name: "two_add_two", Type: eqNat(add(ofNat(2), ofNat(2)), ofNat(4)), Value: reflNat(ofNat(4))},
		// n + 1 = Nat.succ n
		&k.TheoremDecl{Name: "add_one",
			Type:  pi("n", nat, eqNat(add(bv(0), ofNat(1)), apps(k.NewConst("Nat.succ", nil), bv(0)))),
			Value: lam("n", nat, reflNat(apps(k.NewConst("Nat.succ", nil), bv(0))))},
	}
	for _, d := range good {
		if err := env.Add(d); err != nil {
			t.Errorf("rejected %s: %v", d.DeclName(), err)
		}
	}
}

func TestRejects(t *testing.T) {
	cases := []struct {
		decl k.Declaration
		want string
	}{
		{ // (P Q : Prop) → P → Q → P  :=  fun P Q hp hq => hq
			&k.TheoremDecl{Name: "bad_proj",
				Type:  pi("P", prop, pi("Q", prop, pi("hp", bv(1), pi("hq", bv(1), bv(3))))),
				Value: lam("P", prop, lam("Q", prop, lam("hp", bv(1), lam("hq", bv(1), bv(0)))))},
			"expected to have type",
		},
		{ // (n : Nat) → n + 1 = n  :=  fun n => Eq.refl n
			&k.TheoremDecl{Name: "bad_succ",
				Type:  pi("n", nat, eqNat(add(bv(0), ofNat(1)), bv(0))),
				Value: lam("n", nat, reflNat(bv(0)))},
			"expected to have type",
		},
		{ // (n : Nat) → 0 + n = n is true, but not by computation
			&k.TheoremDecl{Name: "bad_zero_add",
				Type:  pi("n", nat, eqNat(add(ofNat(0), bv(0)), bv(0))),
				Value: lam("n", nat, reflNat(bv(0)))},
			"expected to have type",
		},
		{ // 2 + 2 = 5
			&k.TheoremDecl{Name: "bad_arith", Type: eqNat(add(ofNat(2), ofNat(2)), ofNat(5)), Value: reflNat(ofNat(4))},
			"expected to have type",
		},
		{ // theorems must be propositions
			&k.TheoremDecl{Name: "bad_thm", Type: nat, Value: natLt(0)},
			"not a proposition",
		},
		{ // universe parameters must be declared
			&k.AxiomDecl{Name: "bad_univ", Type: k.NewSort(k.Param("v"))},
			"undeclared universe parameter",
		},
		{ // names must be fresh
			&k.AxiomDecl{Name: "Nat", Type: prop},
			"already been declared",
		},
		{ // inductive Bad | mk : (Bad → Prop) → Bad
			&k.InductiveDecl{
				Types: []k.InductiveType{{Name: "Bad", Type: k.NewSort(one), Ctors: []k.Name{"Bad.mk"}, IsRec: true}},
				Ctors: []k.ConstructorDecl{{Name: "Bad.mk", Inductive: "Bad", NumFields: 1,
					Type: pi("f", pi("x", k.NewConst("Bad", nil), prop), k.NewConst("Bad", nil))}},
				Recs: []k.RecursorDecl{{Name: "Bad.rec"}},
			},
			"non positive",
		},
	}
	for _, c := range cases {
		env := loadEnv(t)
		err := env.Add(c.decl)
		if err == nil || !strings.Contains(err.Error(), c.want) {
			t.Errorf("%s: got error %v, want %q", c.decl.DeclName(), err, c.want)
		}
	}
}

// The kernel must not trust the exporter's recursor rules.
func TestRejectsTamperedRecursor(t *testing.T) {
	env := k.NewEnvironment()
	for _, d := range loadDecls(t) {
		if ind, ok := d.(*k.InductiveDecl); ok && ind.Types[0].Name == "Nat" {
			rules := ind.Recs[0].Rules
			// Make Nat.rec on zero return the succ minor premise.
			rules[0].RHS, rules[1].RHS = rules[1].RHS, rules[0].RHS
			if err := env.Add(d); err == nil || !strings.Contains(err.Error(), "does not match") {
				t.Fatalf("tampered Nat.rec: got %v", err)
			}
			return
		}
		if err := env.Add(d); err != nil {
			t.Fatal(err)
		}
	}
	t.Fatal("Nat not found")
}

func TestLevelLeq(t *testing.T) {
	u, v := k.Param("u"), k.Param("v")
	cases := []struct {
		a, b k.Level
		want bool
	}{
		{k.Zero, u, true},
		{u, k.Max(u, v), true},
		{k.Max(u, v), k.Max(v, u), true},
		{k.Succ(u), u, false},
		{u, k.IMax(u, v), false},          // v = 0
		{k.IMax(u, v), k.Max(u, v), true}, // imax ≤ max
		{k.IMax(u, k.Succ(v)), k.Max(u, k.Succ(v)), true},
		{k.Max(one, k.IMax(u, v)), k.Max(one, k.Max(u, v)), true},
		{k.IMax(k.IMax(u, v), v), k.IMax(u, v), true},
		{one, k.IMax(u, v), false},
	}
	for _, c := range cases {
		if got := k.LevelLeq(c.a, c.b); got != c.want {
			t.Errorf("LevelLeq(%s, %s) = %v, want %v", k.LevelString(c.a), k.LevelString(c.b), got, c.want)
		}
	}
}
