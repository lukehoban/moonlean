package kernel_test

import (
	"strings"
	"testing"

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
