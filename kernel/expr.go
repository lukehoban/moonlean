package kernel

import (
	"fmt"
	"math/big"
	"strings"
)

// Name is a hierarchical Lean name, stored in its dotted form ("Nat.add").
type Name string

type BinderInfo uint8

const (
	BinderDefault BinderInfo = iota
	BinderImplicit
	BinderStrictImplicit
	BinderInstImplicit
)

// Expr is a Lean expression. Bound variables use de Bruijn indices; while
// type checking, binders are opened by replacing them with free variables
// (FVar) that carry their type ("locally nameless").
type Expr interface{ meta() *exprMeta }

// exprMeta caches facts that let traversals skip whole subterms.
type exprMeta struct {
	bvarRange     int // 1 + largest loose bound variable index (0 = closed)
	hasFVar       bool
	hasLevelParam bool
}

func (m *exprMeta) meta() *exprMeta { return m }

type BVar struct {
	exprMeta
	Idx int
}

type FVar struct {
	exprMeta
	ID   uint64
	Name Name
	Type Expr
	Info BinderInfo
}

type Sort struct {
	exprMeta
	Level Level
}

type Const struct {
	exprMeta
	Name   Name
	Levels []Level
}

type App struct {
	exprMeta
	Fn, Arg Expr
}

type Lam struct {
	exprMeta
	Name       Name
	Type, Body Expr
	Info       BinderInfo
}

type Pi struct {
	exprMeta
	Name       Name
	Type, Body Expr
	Info       BinderInfo
}

type Let struct {
	exprMeta
	Name              Name
	Type, Value, Body Expr
}

type NatLit struct {
	exprMeta
	Val *big.Int
}

type StrLit struct {
	exprMeta
	Val string
}

// Proj is the Idx-th field (0-based) of Struct, a value of structure StructName.
type Proj struct {
	exprMeta
	StructName Name
	Idx        int
	Struct     Expr
}

func combine(ms ...*exprMeta) exprMeta {
	var r exprMeta
	for _, m := range ms {
		r.bvarRange = max(r.bvarRange, m.bvarRange)
		r.hasFVar = r.hasFVar || m.hasFVar
		r.hasLevelParam = r.hasLevelParam || m.hasLevelParam
	}
	return r
}

func binderMeta(ty, body Expr) exprMeta {
	m := combine(ty.meta(), body.meta())
	m.bvarRange = max(ty.meta().bvarRange, body.meta().bvarRange-1)
	return m
}

func NewBVar(i int) Expr { return &BVar{exprMeta{bvarRange: i + 1}, i} }

func NewSort(l Level) Expr { return &Sort{exprMeta{hasLevelParam: levelHasParam(l)}, l} }

func NewConst(n Name, ls []Level) Expr {
	m := exprMeta{}
	for _, l := range ls {
		m.hasLevelParam = m.hasLevelParam || levelHasParam(l)
	}
	return &Const{m, n, ls}
}

func NewApp(f, a Expr) Expr { return &App{combine(f.meta(), a.meta()), f, a} }

func NewLam(n Name, ty, body Expr, bi BinderInfo) Expr {
	return &Lam{binderMeta(ty, body), n, ty, body, bi}
}

func NewPi(n Name, ty, body Expr, bi BinderInfo) Expr {
	return &Pi{binderMeta(ty, body), n, ty, body, bi}
}

func NewLet(n Name, ty, val, body Expr) Expr {
	m := combine(ty.meta(), val.meta(), body.meta())
	m.bvarRange = max(ty.meta().bvarRange, val.meta().bvarRange, body.meta().bvarRange-1)
	return &Let{m, n, ty, val, body}
}

func NewNatLit(v *big.Int) Expr { return &NatLit{Val: v} }
func NewStrLit(s string) Expr   { return &StrLit{Val: s} }

func NewProj(s Name, idx int, e Expr) Expr { return &Proj{*e.meta(), s, idx, e} }

func mkApps(f Expr, args ...Expr) Expr {
	for _, a := range args {
		f = NewApp(f, a)
	}
	return f
}

// getAppArgs splits `f a1 ... an` into f and [a1, ..., an].
func getAppArgs(e Expr) (Expr, []Expr) {
	n := 0
	for a, ok := e.(*App); ok; a, ok = a.Fn.(*App) {
		n++
	}
	args := make([]Expr, n)
	for i := n - 1; i >= 0; i-- {
		a := e.(*App)
		args[i] = a.Arg
		e = a.Fn
	}
	return e, args
}

func appHeadConst(e Expr) (*Const, []Expr) {
	f, args := getAppArgs(e)
	c, _ := f.(*Const)
	return c, args
}

// ---------------------------------------------------------------------------
// Traversal

// rewrite rebuilds e bottom-up. fn is called on every subterm first (with the
// number of binders above it); if it returns done, its result is used as-is.
// Results are cached so shared subterms (exports are DAGs) are visited once.
func rewrite(e Expr, fn func(e Expr, depth int) (Expr, bool)) Expr {
	type key struct {
		e     Expr
		depth int
	}
	cache := map[key]Expr{}
	var visit func(e Expr, depth int) Expr
	visit = func(e Expr, depth int) Expr {
		if r, done := fn(e, depth); done {
			return r
		}
		k := key{e, depth}
		if r, ok := cache[k]; ok {
			return r
		}
		r := e
		switch e := e.(type) {
		case *App:
			f, a := visit(e.Fn, depth), visit(e.Arg, depth)
			if f != e.Fn || a != e.Arg {
				r = NewApp(f, a)
			}
		case *Lam:
			t, b := visit(e.Type, depth), visit(e.Body, depth+1)
			if t != e.Type || b != e.Body {
				r = NewLam(e.Name, t, b, e.Info)
			}
		case *Pi:
			t, b := visit(e.Type, depth), visit(e.Body, depth+1)
			if t != e.Type || b != e.Body {
				r = NewPi(e.Name, t, b, e.Info)
			}
		case *Let:
			t, v, b := visit(e.Type, depth), visit(e.Value, depth), visit(e.Body, depth+1)
			if t != e.Type || v != e.Value || b != e.Body {
				r = NewLet(e.Name, t, v, b)
			}
		case *Proj:
			if s := visit(e.Struct, depth); s != e.Struct {
				r = NewProj(e.StructName, e.Idx, s)
			}
		}
		cache[k] = r
		return r
	}
	return visit(e, 0)
}

// Instantiate replaces bound variable 0 in body with v (which must be closed)
// and shifts the other loose bound variables down by one.
func Instantiate(body, v Expr) Expr {
	return rewrite(body, func(e Expr, depth int) (Expr, bool) {
		if e.meta().bvarRange <= depth {
			return e, true
		}
		if b, ok := e.(*BVar); ok {
			switch {
			case b.Idx == depth:
				return v, true
			case b.Idx > depth:
				return NewBVar(b.Idx - 1), true
			}
			return e, true
		}
		return nil, false
	})
}

// Abstract replaces the free variable fv with bound variable 0.
func Abstract(e Expr, fv *FVar) Expr {
	return rewrite(e, func(e Expr, depth int) (Expr, bool) {
		if !e.meta().hasFVar {
			return e, true
		}
		if f, ok := e.(*FVar); ok {
			if f.ID == fv.ID {
				return NewBVar(depth), true
			}
			return e, true
		}
		return nil, false
	})
}

// InstantiateLevelParams substitutes universe levels for universe parameters.
func InstantiateLevelParams(e Expr, names []Name, levels []Level) Expr {
	if len(names) == 0 {
		return e
	}
	return rewrite(e, func(e Expr, depth int) (Expr, bool) {
		if !e.meta().hasLevelParam {
			return e, true
		}
		switch e := e.(type) {
		case *Sort:
			return NewSort(InstantiateLevel(e.Level, names, levels)), true
		case *Const:
			ls := make([]Level, len(e.Levels))
			for i, l := range e.Levels {
				ls[i] = InstantiateLevel(l, names, levels)
			}
			return NewConst(e.Name, ls), true
		}
		return nil, false
	})
}

// mkPi builds `Π (fvs...), body`, abstracting over the free variables.
func mkPi(fvs []*FVar, body Expr) Expr {
	for i := len(fvs) - 1; i >= 0; i-- {
		body = NewPi(fvs[i].Name, fvs[i].Type, Abstract(body, fvs[i]), fvs[i].Info)
	}
	return body
}

// mkLam builds `fun (fvs...) => body`.
func mkLam(fvs []*FVar, body Expr) Expr {
	for i := len(fvs) - 1; i >= 0; i-- {
		body = NewLam(fvs[i].Name, fvs[i].Type, Abstract(body, fvs[i]), fvs[i].Info)
	}
	return body
}

func fvarsToExprs(fvs []*FVar) []Expr {
	es := make([]Expr, len(fvs))
	for i, f := range fvs {
		es[i] = f
	}
	return es
}

// occursConst reports whether constant n appears in e.
func occursConst(n Name, e Expr) bool {
	found := false
	rewrite(e, func(e Expr, _ int) (Expr, bool) {
		if found {
			return e, true
		}
		if c, ok := e.(*Const); ok && c.Name == n {
			found = true
		}
		return nil, false
	})
	return found
}

// ---------------------------------------------------------------------------
// Printing (for error messages)

func ExprString(e Expr) string {
	var sb strings.Builder
	budget := 400
	var pr func(e Expr)
	pr = func(e Expr) {
		if budget--; budget < 0 {
			sb.WriteString("…")
			return
		}
		switch e := e.(type) {
		case *BVar:
			fmt.Fprintf(&sb, "#%d", e.Idx)
		case *FVar:
			sb.WriteString(string(e.Name))
		case *Sort:
			fmt.Fprintf(&sb, "Sort %s", LevelString(e.Level))
		case *Const:
			sb.WriteString(string(e.Name))
			if len(e.Levels) > 0 {
				ls := make([]string, len(e.Levels))
				for i, l := range e.Levels {
					ls[i] = LevelString(l)
				}
				fmt.Fprintf(&sb, ".{%s}", strings.Join(ls, ", "))
			}
		case *App:
			f, args := getAppArgs(e)
			sb.WriteString("(")
			pr(f)
			for _, a := range args {
				sb.WriteString(" ")
				pr(a)
			}
			sb.WriteString(")")
		case *Lam:
			fmt.Fprintf(&sb, "(fun (%s : ", e.Name)
			pr(e.Type)
			sb.WriteString(") => ")
			pr(e.Body)
			sb.WriteString(")")
		case *Pi:
			fmt.Fprintf(&sb, "((%s : ", e.Name)
			pr(e.Type)
			sb.WriteString(") → ")
			pr(e.Body)
			sb.WriteString(")")
		case *Let:
			fmt.Fprintf(&sb, "(let %s : ", e.Name)
			pr(e.Type)
			sb.WriteString(" := ")
			pr(e.Value)
			sb.WriteString("; ")
			pr(e.Body)
			sb.WriteString(")")
		case *NatLit:
			sb.WriteString(e.Val.String())
		case *StrLit:
			fmt.Fprintf(&sb, "%q", e.Val)
		case *Proj:
			pr(e.Struct)
			fmt.Fprintf(&sb, ".%d", e.Idx+1)
		}
	}
	pr(e)
	return sb.String()
}
