package kernel_test

import (
	"bytes"
	"os"
	"regexp"
	"slices"
	"strings"
	"testing"

	"github.com/lukehoban/nael/export"
	k "github.com/lukehoban/nael/kernel"
)

// checkTheorems adds each theorem to a fresh copy of the export's environment
// and checks that it is accepted (ok) or rejected with a type mismatch.
func checkTheorems(t *testing.T, file string, cases []*k.TheoremDecl, ok bool) {
	t.Helper()
	decls := loadExport(t, file)
	for _, d := range cases {
		err := envOf(t, decls).Add(d)
		switch {
		case ok && err != nil:
			t.Errorf("rejected %s: %v", d.Name, err)
		case !ok && (err == nil || !strings.Contains(err.Error(), "expected to have type")):
			t.Errorf("%s: got error %v, want a type mismatch", d.Name, err)
		}
	}
}

// ---------------------------------------------------------------------------
// Quotients (tests/lean/funext.ndjson)

func TestFunextExport(t *testing.T) {
	env := envOf(t, loadExport(t, "funext.ndjson"))
	for _, n := range []k.Name{"Quot", "Quot.mk", "Quot.lift", "Quot.ind", "Quot.sound", "funext", "funextTarget"} {
		if _, ok := env.Get(n); !ok {
			t.Errorf("%s missing", n)
		}
	}
}

// (h : ∀ a b, a = b → a+1 = b+1) → Quot.lift Nat.succ h (Quot.mk (· = ·) 3) = n
func quotLiftMk(n int64) *k.TheoremDecl {
	succ := k.NewConst("Nat.succ", nil)
	r := lam("a", nat, lam("b", nat, eqNat(bv(1), bv(0))))
	hType := pi("a", nat, pi("b", nat, pi("h", apps(r, bv(1), bv(0)), eqNat(apps(succ, bv(2)), apps(succ, bv(1))))))
	mk := apps(k.NewConst("Quot.mk", []k.Level{one}), nat, r, natLt(3))
	lift := apps(k.NewConst("Quot.lift", []k.Level{one, one}), nat, r, nat, succ, bv(0), mk)
	return &k.TheoremDecl{Name: "quot_lift_mk", Type: pi("h", hType, eqNat(lift, natLt(n))),
		Value: lam("h", hType, reflNat(natLt(n)))}
}

func TestQuotLiftReduces(t *testing.T) {
	checkTheorems(t, "funext.ndjson", []*k.TheoremDecl{quotLiftMk(4)}, true)
	checkTheorems(t, "funext.ndjson", []*k.TheoremDecl{quotLiftMk(5)}, false)
}

// The kernel builds the quotient constants' types itself: an exported
// Quot.ind without its induction hypothesis would prove anything about Quot.
func TestRejectsTamperedQuot(t *testing.T) {
	env := k.NewEnvironment()
	for _, d := range loadExport(t, "funext.ndjson") {
		if q, ok := d.(*k.QuotDecl); ok && q.Kind == k.QuotInd {
			u := k.NewSort(k.Param(q.LevelParams[0]))
			quot := k.NewConst("Quot", []k.Level{k.Param(q.LevelParams[0])})
			rel := pi("a", bv(0), pi("b", bv(1), prop))
			// Π {α : Sort u} {r : α → α → Prop} {β : Quot r → Prop} (q : Quot r), β q
			q.Type = pi("α", u, pi("r", rel, pi("β", pi("q", apps(quot, bv(1), bv(0)), prop),
				pi("q", apps(quot, bv(2), bv(1)), apps(bv(1), bv(0))))))
			if err := env.Add(d); err == nil || !strings.Contains(err.Error(), "expected") {
				t.Fatalf("tampered Quot.ind: got %v", err)
			}
			return
		}
		if err := env.Add(d); err != nil {
			t.Fatal(err)
		}
	}
	t.Fatal("Quot.ind not found")
}

// ---------------------------------------------------------------------------
// Strings (tests/lean/strdecide.ndjson)

var (
	str     = k.NewConst("String", nil)
	boolTy  = k.NewConst("Bool", nil)
	boolTru = k.NewConst("Bool.true", nil)
	strLit  = k.NewStrLit
)

func eqStr(a, b k.Expr) k.Expr { return apps(k.NewConst("Eq", []k.Level{one}), str, a, b) }

func appendStr(a, b k.Expr) k.Expr {
	inst := apps(k.NewConst("instHAppendOfAppend", []k.Level{k.Zero}), str, k.NewConst("instAppendString", nil))
	return apps(k.NewConst("HAppend.hAppend", []k.Level{k.Zero, k.Zero, k.Zero}), str, str, str, inst, a, b)
}

// a ++ b = c := Eq.refl c
func strRefl(a, b, c string) *k.TheoremDecl {
	return &k.TheoremDecl{Name: k.Name("refl_" + c), Type: eqStr(appendStr(strLit(a), strLit(b)), strLit(c)),
		Value: apps(k.NewConst("Eq.refl", []k.Level{one}), str, strLit(c))}
}

// a ++ b = c := by decide, i.e. Eq.refl true : decide (a ++ b = c) = true
func strDecide(a, b, c string) *k.TheoremDecl {
	lhs := appendStr(strLit(a), strLit(b))
	dec := apps(k.NewConst("Decidable.decide", nil), eqStr(lhs, strLit(c)),
		apps(k.NewConst("instDecidableEqString", nil), lhs, strLit(c)))
	return &k.TheoremDecl{Name: k.Name("decide_" + c),
		Type:  apps(k.NewConst("Eq", []k.Level{one}), boolTy, dec, boolTru),
		Value: apps(k.NewConst("Eq.refl", []k.Level{one}), boolTy, boolTru)}
}

func TestStrDecideExport(t *testing.T) {
	env := envOf(t, loadExport(t, "strdecide.ndjson"))
	if _, ok := env.Get("strDecideTarget"); !ok {
		t.Error("strDecideTarget missing")
	}
}

func TestStringLiterals(t *testing.T) {
	checkTheorems(t, "strdecide.ndjson", []*k.TheoremDecl{
		strRefl("ab", "c", "abc"),
		strRefl("", "", ""),
		strRefl("aé", "😀", "aé😀"), // 1-, 2- and 4-byte UTF-8 encodings
		strDecide("ab", "c", "abc"),
	}, true)
	checkTheorems(t, "strdecide.ndjson", []*k.TheoremDecl{
		strRefl("ab", "c", "abd"),
		strRefl("ab", "c", "ab"),
		strRefl("é", "", "e"),
		strDecide("ab", "c", "abd"),
	}, false)
}

// ---------------------------------------------------------------------------
// Mutual and nested inductives (tests/lean/mutual.ndjson, nested.ndjson)

func TestMutualNestedExports(t *testing.T) {
	for file, names := range map[string][]k.Name{
		"mutual.ndjson": {"Even.rec", "Odd.rec", "Tm.rec", "Spine.rec", "Ord'.rec", "even4", "mutualSize", "ordDepth"},
		"nested.ndjson": {"Tree.rec", "Tree.rec_1", "Rose.rec_1", "Rose.rec_2", "Expr'.rec", "Stmt.rec", "Expr'.rec_1",
			"Lean.Syntax.rec_2", "treeSize", "roseRec", "exprRec", "syntaxRec"},
	} {
		env := envOf(t, loadExport(t, file))
		for _, n := range names {
			if _, ok := env.Get(n); !ok {
				t.Errorf("%s: %s missing", file, n)
			}
		}
	}
}

// tamperInductive adds the export's declarations up to the inductive
// declaration containing type name, which is first modified by tamper; it
// returns the error from adding that declaration.
func tamperInductive(t *testing.T, file string, name k.Name, tamper func(*k.InductiveDecl)) error {
	t.Helper()
	env := k.NewEnvironment()
	for _, d := range loadExport(t, file) {
		if ind, ok := d.(*k.InductiveDecl); ok {
			for _, ty := range ind.Types {
				if ty.Name == name {
					tamper(ind)
					return env.Add(d)
				}
			}
		}
		if err := env.Add(d); err != nil {
			t.Fatal(err)
		}
	}
	t.Fatalf("%s not found", name)
	return nil
}

func findRec(t *testing.T, d *k.InductiveDecl, name k.Name) *k.RecursorDecl {
	for i := range d.Recs {
		if d.Recs[i].Name == name {
			return &d.Recs[i]
		}
	}
	t.Fatalf("%s not found", name)
	return nil
}

// The exported recursors of mutual and nested types are checked against the
// generated ones, including those of the auxiliary types (Tree.rec_1, on List Tree).
func TestRejectsTamperedMutualNested(t *testing.T) {
	cases := []struct {
		file   string
		ty     k.Name
		tamper func(*testing.T, *k.InductiveDecl)
		want   string
	}{
		{"mutual.ndjson", "Tm", func(t *testing.T, d *k.InductiveDecl) {
			r := findRec(t, d, "Spine.rec").Rules
			r[0].RHS, r[1].RHS = r[1].RHS, r[0].RHS
		}, "does not match"},
		{"mutual.ndjson", "Even", func(t *testing.T, d *k.InductiveDecl) {
			d.Recs[0].Type, d.Recs[1].Type = d.Recs[1].Type, d.Recs[0].Type
		}, "has type"},
		{"mutual.ndjson", "Even", func(t *testing.T, d *k.InductiveDecl) {
			*findRec(t, d, "Even.rec") = *findRec(t, d, "Odd.rec")
		}, "duplicate recursor"},
		{"nested.ndjson", "Tree", func(t *testing.T, d *k.InductiveDecl) {
			r := findRec(t, d, "Tree.rec_1").Rules
			r[0].RHS, r[1].RHS = r[1].RHS, r[0].RHS
		}, "does not match"},
		{"nested.ndjson", "Rose", func(t *testing.T, d *k.InductiveDecl) {
			d.Recs = slices.DeleteFunc(d.Recs, func(r k.RecursorDecl) bool { return r.Name == "Rose.rec_2" })
		}, "expected 3 recursors"},
		{"nested.ndjson", "Tree", func(t *testing.T, d *k.InductiveDecl) { d.Types[0].NumNested = 0 }, "numNested"},
	}
	for _, c := range cases {
		err := tamperInductive(t, c.file, c.ty, func(d *k.InductiveDecl) { c.tamper(t, d) })
		if err == nil || !strings.Contains(err.Error(), c.want) {
			t.Errorf("tampered %s: got %v, want %q", c.ty, err, c.want)
		}
	}
}

// inductive name | mk : fields → name, with a dummy exported recursor.
func badInductive(name k.Name, numFields int, ctor func(self k.Expr) k.Expr) *k.InductiveDecl {
	self := k.NewConst(name, nil)
	return &k.InductiveDecl{
		Types: []k.InductiveType{{Name: name, Type: k.NewSort(one), Ctors: []k.Name{name + ".mk"}, IsRec: true}},
		Ctors: []k.ConstructorDecl{{Name: name + ".mk", Inductive: name, NumFields: numFields, Type: ctor(self)}},
		Recs:  []k.RecursorDecl{{Name: name + ".rec"}},
	}
}

func TestRejectsInvalidNested(t *testing.T) {
	list := func(e k.Expr) k.Expr { return apps(k.NewConst("List", []k.Level{k.Zero}), e) }
	cases := []struct {
		decl *k.InductiveDecl
		want string
	}{
		// inductive Bad | mk : List (Bad → Nat) → Bad
		{badInductive("Bad", 1, func(self k.Expr) k.Expr { return pi("x", list(pi("b", self, nat)), self) }), "non positive"},
		// inductive Bad | mk : _nested.List_1 → Bad
		{badInductive("Bad", 1, func(self k.Expr) k.Expr { return pi("x", k.NewConst("_nested.List_1", nil), self) }),
			"reserved prefix"},
		// inductive Bad | mk : (n : Nat) → List (Fin n × Bad) → Bad: the
		// parameters of a nested occurrence may not depend on fields.
		{badInductive("Bad", 2, func(self k.Expr) k.Expr {
			prod := apps(k.NewConst("Prod", []k.Level{k.Zero, k.Zero}), apps(k.NewConst("Fin", nil), bv(0)), self)
			return pi("n", nat, pi("x", list(prod), self))
		}), "cannot contain local variables"},
		// inductive Bad | mk : List.{} Bad → Bad
		{badInductive("Bad", 1, func(self k.Expr) k.Expr { return pi("x", apps(k.NewConst("List", nil), self), self) }),
			"incorrect number of universe levels"},
	}
	for _, c := range cases {
		err := envOf(t, loadExport(t, "nested.ndjson")).Add(c.decl)
		if err == nil || !strings.Contains(err.Error(), c.want) {
			t.Errorf("%s: got error %v, want %q", k.ExprString(c.decl.Ctors[0].Type), err, c.want)
		}
	}
}

// inductive B (α : Type) | mk : B Nat → B α: parameters must be uniform.
func TestRejectsNonUniformParam(t *testing.T) {
	b := k.NewConst("B", nil)
	d := &k.InductiveDecl{
		Types: []k.InductiveType{{Name: "B", Type: pi("α", k.NewSort(one), k.NewSort(one)), NumParams: 1,
			Ctors: []k.Name{"B.mk"}, IsRec: true}},
		Ctors: []k.ConstructorDecl{{Name: "B.mk", Inductive: "B", NumParams: 1, NumFields: 1,
			Type: pi("α", k.NewSort(one), pi("x", apps(b, nat), apps(b, bv(1))))}},
		Recs: []k.RecursorDecl{{Name: "B.rec"}},
	}
	if err := loadEnv(t).Add(d); err == nil || !strings.Contains(err.Error(), "must be applied to the parameters") {
		t.Errorf("got %v", err)
	}
}

// Nat.zero counts as the literal 0 in Nat acceleration: without it,
// Nat.add Nat.zero 2^62 unfolds Nat.add 2^62 times.
func TestNatZeroLiteral(t *testing.T) {
	big := natLt(1 << 62)
	sum := apps(k.NewConst("Nat.add", nil), k.NewConst("Nat.zero", nil), big)
	checkTheorems(t, "basic.ndjson", []*k.TheoremDecl{{Name: "zero_add_big", Type: eqNat(sum, big), Value: reflNat(big)}}, true)
}

// The kernel does not require constructors to be named after their type. The
// auxiliary copies of such constructors keep their names, as in Lean, so they
// clash with the originals instead of being restored to some other constant.
func TestRejectsNestedThroughOddlyNamedCtor(t *testing.T) {
	data, err := os.ReadFile("../tests/lean/nested.ndjson")
	if err != nil {
		t.Fatal(err)
	}
	two := regexp.MustCompile(`\{"in":(\d+),"str":\{"pre":0,"str":"Two"\}\}`).FindSubmatch(data)
	ctorA := regexp.MustCompile(`\{"in":(\d+),"str":\{"pre":` + string(two[1]) + `,"str":"a"\}\}`)
	for _, name := range []string{"c", "Twoa"} {
		renamed := ctorA.ReplaceAll(data, []byte(`{"in":$1,"str":{"pre":0,"str":"`+name+`"}}`))
		decls, err := export.Parse(bytes.NewReader(renamed))
		if err != nil {
			t.Fatal(err)
		}
		env := k.NewEnvironment()
		for _, d := range decls {
			if err = env.Add(d); err != nil {
				break
			}
		}
		if err == nil || !strings.Contains(err.Error(), "UsesTwo") || !strings.Contains(err.Error(), "already been declared") {
			t.Errorf("Two.a renamed to %s: got %v", name, err)
		}
	}
}
