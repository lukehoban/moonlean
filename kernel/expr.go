package kernel

import (
	"encoding/binary"
	"fmt"
	"math/big"
	"strings"
	"sync"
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
//
// Every Expr except FVar is hash-consed: the New* constructors return the
// same pointer for structurally equal terms. So `t == s` is structural
// equality, and the type checker's pointer-keyed caches hit for any equal
// term, however it was built. Binder names and binder info are not part of
// the identity (the kernel ignores them), so alpha-equivalent terms share a
// node and keep the names of whichever copy was built first.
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

// FVar is a free variable: an opened binder. FVars are unique by ID.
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

// Binding is the shared shape of Lam and Pi: a binder `(Name : Type)` over
// Body, in which bound variable 0 refers to the binder.
type Binding struct {
	exprMeta
	Name       Name
	Type, Body Expr
	Info       BinderInfo
}

func (b *Binding) binding() *Binding { return b }

// binder is implemented by *Lam and *Pi.
type binder interface {
	Expr
	binding() *Binding
}

type Lam struct{ Binding } // fun (Name : Type) => Body
type Pi struct{ Binding }  // (Name : Type) → Body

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

// ---------------------------------------------------------------------------
// Hash-consing

// internTable maps a node's shallow key (its children, which are already
// interned, plus its own data) to the unique node with that key. Tables are
// global and never shrink, which is fine for a one-shot checker.
type internTable[K comparable, V any] struct {
	mu sync.Mutex
	m  map[K]V
}

func (t *internTable[K, V]) get(k K, mk func() V) V {
	t.mu.Lock()
	defer t.mu.Unlock()
	if v, ok := t.m[k]; ok {
		return v
	}
	if t.m == nil {
		t.m = map[K]V{}
	}
	v := mk()
	t.m[k] = v
	return v
}

type constKey struct {
	name   Name
	levels string // level ids, 4 bytes each
}

type binderKey struct{ ty, body Expr }

type letKey struct{ ty, val, body Expr }

type natKey struct {
	small uint64
	big   string // decimal digits, if the value does not fit in a uint64
}

type projKey struct {
	name Name
	idx  int
	e    Expr
}

var (
	bvars   internTable[int, *BVar]
	sorts   internTable[Level, *Sort]
	consts  internTable[constKey, *Const]
	apps    internTable[[2]Expr, *App]
	lams    internTable[binderKey, *Lam]
	pis     internTable[binderKey, *Pi]
	lets    internTable[letKey, *Let]
	natLits internTable[natKey, *NatLit]
	strLits internTable[string, *StrLit]
	projs   internTable[projKey, *Proj]
)

func NewBVar(i int) Expr {
	return bvars.get(i, func() *BVar { return &BVar{exprMeta{bvarRange: i + 1}, i} })
}

func NewSort(l Level) Expr {
	return sorts.get(l, func() *Sort { return &Sort{exprMeta{hasLevelParam: levelHasParam(l)}, l} })
}

func NewConst(n Name, ls []Level) Expr {
	var ids []byte
	for _, l := range ls {
		ids = binary.LittleEndian.AppendUint32(ids, l.id())
	}
	return consts.get(constKey{n, string(ids)}, func() *Const {
		m := exprMeta{}
		for _, l := range ls {
			m.hasLevelParam = m.hasLevelParam || levelHasParam(l)
		}
		return &Const{m, n, ls}
	})
}

func NewApp(f, a Expr) Expr {
	return apps.get([2]Expr{f, a}, func() *App { return &App{combine(f.meta(), a.meta()), f, a} })
}

func NewLam(n Name, ty, body Expr, bi BinderInfo) Expr {
	return lams.get(binderKey{ty, body}, func() *Lam { return &Lam{Binding{binderMeta(ty, body), n, ty, body, bi}} })
}

func NewPi(n Name, ty, body Expr, bi BinderInfo) Expr {
	return pis.get(binderKey{ty, body}, func() *Pi { return &Pi{Binding{binderMeta(ty, body), n, ty, body, bi}} })
}

// rebuildBinder returns a binder of the same kind and name as b.
func rebuildBinder(b binder, ty, body Expr) Expr {
	bb := b.binding()
	if _, ok := b.(*Lam); ok {
		return NewLam(bb.Name, ty, body, bb.Info)
	}
	return NewPi(bb.Name, ty, body, bb.Info)
}

func NewLet(n Name, ty, val, body Expr) Expr {
	return lets.get(letKey{ty, val, body}, func() *Let {
		m := combine(ty.meta(), val.meta(), body.meta())
		m.bvarRange = max(ty.meta().bvarRange, val.meta().bvarRange, body.meta().bvarRange-1)
		return &Let{m, n, ty, val, body}
	})
}

func NewNatLit(v *big.Int) Expr {
	k := natKey{small: v.Uint64()}
	if !v.IsUint64() {
		k = natKey{big: v.String()}
	}
	return natLits.get(k, func() *NatLit { return &NatLit{Val: v} })
}

func NewStrLit(s string) Expr {
	return strLits.get(s, func() *StrLit { return &StrLit{Val: s} })
}

func NewProj(s Name, idx int, e Expr) Expr {
	return projs.get(projKey{s, idx, e}, func() *Proj { return &Proj{*e.meta(), s, idx, e} })
}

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
		case binder:
			b := e.binding()
			t, body := visit(b.Type, depth), visit(b.Body, depth+1)
			if t != b.Type || body != b.Body {
				r = rebuildBinder(e, t, body)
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

// instantiateRev substitutes vs for the loose bound variables of body, with
// the last element replacing #0 (the innermost binder), the one before it #1,
// and so on. The other loose bound variables are shifted down by len(vs).
// The vs must be closed. (Lean: instantiate_rev.)
func instantiateRev(body Expr, vs []Expr) Expr {
	n := len(vs)
	if n == 0 || body.meta().bvarRange == 0 {
		return body
	}
	return rewrite(body, func(e Expr, depth int) (Expr, bool) {
		if e.meta().bvarRange <= depth {
			return e, true
		}
		if b, ok := e.(*BVar); ok {
			if i := b.Idx - depth; i < n {
				return vs[n-1-i], true
			}
			return NewBVar(b.Idx - n), true
		}
		return nil, false
	})
}

// Instantiate replaces bound variable 0 in body with v (which must be closed).
func Instantiate(body, v Expr) Expr { return instantiateRev(body, []Expr{v}) }

// abstractFVars is the inverse of instantiateRev: it replaces fvs[len-1] by
// #0, fvs[len-2] by #1, and so on.
func abstractFVars(e Expr, fvs []*FVar) Expr {
	if len(fvs) == 0 || !e.meta().hasFVar {
		return e
	}
	return rewrite(e, func(e Expr, depth int) (Expr, bool) {
		if !e.meta().hasFVar {
			return e, true
		}
		if f, ok := e.(*FVar); ok {
			for j := len(fvs) - 1; j >= 0; j-- {
				if fvs[j].ID == f.ID {
					return NewBVar(depth + len(fvs) - 1 - j), true
				}
			}
			return e, true
		}
		return nil, false
	})
}

// InstantiateLevelParams substitutes universe levels for universe parameters.
func InstantiateLevelParams(e Expr, names []Name, levels []Level) Expr {
	if len(names) == 0 || !e.meta().hasLevelParam {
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
func mkPi(fvs []*FVar, body Expr) Expr { return mkBinders(NewPi, fvs, body) }

// mkLam builds `fun (fvs...) => body`.
func mkLam(fvs []*FVar, body Expr) Expr { return mkBinders(NewLam, fvs, body) }

func mkBinders(mk func(Name, Expr, Expr, BinderInfo) Expr, fvs []*FVar, body Expr) Expr {
	body = abstractFVars(body, fvs)
	for i := len(fvs) - 1; i >= 0; i-- {
		body = mk(fvs[i].Name, abstractFVars(fvs[i].Type, fvs[:i]), body, fvs[i].Info)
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

// ExprString prints e for error messages. Bound variables are shown by the
// name of their binder.
func ExprString(e Expr) string {
	var sb strings.Builder
	budget := 400
	var names []Name // binders in scope, innermost last
	var pr func(e Expr)
	pr = func(e Expr) {
		if budget--; budget < 0 {
			sb.WriteString("…")
			return
		}
		switch e := e.(type) {
		case *BVar:
			if i := len(names) - 1 - e.Idx; i >= 0 {
				sb.WriteString(string(names[i]))
			} else {
				fmt.Fprintf(&sb, "#%d", e.Idx)
			}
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
		case binder:
			b := e.binding()
			open, arrow := "(fun (", ") => "
			if _, ok := e.(*Pi); ok {
				open, arrow = "((", ") → "
			}
			fmt.Fprintf(&sb, "%s%s : ", open, b.Name)
			pr(b.Type)
			sb.WriteString(arrow)
			names = append(names, b.Name)
			pr(b.Body)
			names = names[:len(names)-1]
			sb.WriteString(")")
		case *Let:
			fmt.Fprintf(&sb, "(let %s : ", e.Name)
			pr(e.Type)
			sb.WriteString(" := ")
			pr(e.Value)
			sb.WriteString("; ")
			names = append(names, e.Name)
			pr(e.Body)
			names = names[:len(names)-1]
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
