// Package export reads the lean4export NDJSON format (version 3.x).
// See https://github.com/leanprover/lean4export/blob/master/format_ndjson.md
package export

import (
	"bufio"
	"encoding/json"
	"fmt"
	"io"
	"math/big"
	"strings"

	k "github.com/lukehoban/nael/kernel"
)

// line is one line of the export. Exactly one group of fields is set: a name
// (in + str/num), a level (il + succ/max/imax/param), an expression
// (ie + bvar/sort/...), the metadata header, or a declaration.
type line struct {
	Meta *struct {
		Format struct{ Version string }
	}

	In  *int
	Str *struct {
		Pre int
		Str string
	}
	Num *struct {
		Pre int
		I   *big.Int
	}

	Il    *int
	Succ  *int
	Max   *[2]int
	IMax  *[2]int `json:"imax"`
	Param *int

	Ie    *int
	BVar  *int `json:"bvar"`
	Sort  *int
	Const *struct {
		Name int
		Us   []int
	}
	App  *struct{ Fn, Arg int }
	Lam  *binderJSON
	Pi   *binderJSON `json:"forallE"`
	Let  *binderJSON `json:"letE"`
	Proj *struct {
		TypeName int
		Idx      int
		Struct   int
	}
	NatVal *string
	StrVal *string
	MData  *struct{ Expr int } `json:"mdata"`

	Axiom  *constJSON
	Def    *constJSON
	Thm    *constJSON
	Opaque *constJSON
	Quot   *struct {
		constJSON
		Kind string
	}
	Inductive *inductiveJSON
}

type binderJSON struct {
	Name, Type, Body, Value int
	BinderInfo              string
}

type constJSON struct {
	Name        int
	LevelParams []int
	Type        int
	Value       int
	Hints       json.RawMessage
	Safety      string
	IsUnsafe    bool
}

type inductiveJSON struct {
	Types []struct {
		constJSON
		NumParams, NumIndices int
		Ctors                 []int
		NumNested             int
		IsRec, IsReflexive    bool
	}
	Ctors []struct {
		constJSON
		Induct, Cidx, NumParams, NumFields int
	}
	Recs []struct {
		constJSON
		NumParams, NumIndices, NumMotives, NumMinors int
		K                                            bool
		Rules                                        []struct{ Ctor, Nfields, Rhs int }
	}
}

// parser holds the name, level and expression tables. Lookups never fail
// outright: they record the first error in err (checked after each line) and
// return a placeholder, which keeps the decoding code free of error plumbing.
type parser struct {
	names  []k.Name
	levels []k.Level
	exprs  []k.Expr
	decls  []k.Declaration
	err    error
}

// Parse reads an export file and returns its declarations in order.
func Parse(r io.Reader) ([]k.Declaration, error) {
	p := &parser{names: []k.Name{""}, levels: []k.Level{k.Zero}}
	sc := bufio.NewScanner(r)
	sc.Buffer(make([]byte, 1<<20), 1<<30)
	for n := 1; sc.Scan(); n++ {
		var l line
		if err := json.Unmarshal(sc.Bytes(), &l); err != nil {
			return nil, fmt.Errorf("line %d: %w", n, err)
		}
		p.parseLine(&l)
		if p.err != nil {
			return nil, fmt.Errorf("line %d: %w", n, p.err)
		}
	}
	if err := sc.Err(); err != nil {
		return nil, err
	}
	return p.decls, nil
}

func (p *parser) fail(format string, args ...any) {
	if p.err == nil {
		p.err = fmt.Errorf(format, args...)
	}
}

func (p *parser) parseLine(l *line) {
	switch {
	case l.Meta != nil:
		if v := l.Meta.Format.Version; !strings.HasPrefix(v, "3.") {
			p.fail("unsupported export format version %q", v)
		}
	case l.In != nil:
		set(&p.names, *l.In, p.parseName(l))
	case l.Il != nil:
		set(&p.levels, *l.Il, p.parseLevel(l))
	case l.Ie != nil:
		set(&p.exprs, *l.Ie, p.parseExpr(l))
	default:
		if d := p.parseDecl(l); d != nil {
			p.decls = append(p.decls, d)
		}
	}
}

// set stores v at index i, growing the table as needed.
func set[T any](tbl *[]T, i int, v T) {
	for len(*tbl) <= i {
		var zero T
		*tbl = append(*tbl, zero)
	}
	(*tbl)[i] = v
}

func (p *parser) name(i int) k.Name {
	if i < 0 || i >= len(p.names) {
		p.fail("unknown name index %d", i)
		return ""
	}
	return p.names[i]
}

func (p *parser) nameList(is []int) []k.Name {
	ns := make([]k.Name, len(is))
	for j, i := range is {
		ns[j] = p.name(i)
	}
	return ns
}

func (p *parser) level(i int) k.Level {
	if i < 0 || i >= len(p.levels) || p.levels[i] == nil {
		p.fail("unknown level index %d", i)
		return k.Zero
	}
	return p.levels[i]
}

var placeholder = k.NewSort(k.Zero)

func (p *parser) expr(i int) k.Expr {
	if i < 0 || i >= len(p.exprs) || p.exprs[i] == nil {
		p.fail("unknown expression index %d", i)
		return placeholder
	}
	return p.exprs[i]
}

func join(pre k.Name, s string) k.Name {
	if pre == "" {
		return k.Name(s)
	}
	return pre + "." + k.Name(s)
}

func (p *parser) parseName(l *line) k.Name {
	switch {
	case l.Str != nil:
		return join(p.name(l.Str.Pre), l.Str.Str)
	case l.Num != nil && l.Num.I != nil:
		return join(p.name(l.Num.Pre), l.Num.I.String())
	}
	p.fail("unknown name kind")
	return ""
}

func (p *parser) parseLevel(l *line) k.Level {
	switch {
	case l.Succ != nil:
		return k.Succ(p.level(*l.Succ))
	case l.Max != nil:
		return k.Max(p.level(l.Max[0]), p.level(l.Max[1]))
	case l.IMax != nil:
		return k.IMax(p.level(l.IMax[0]), p.level(l.IMax[1]))
	case l.Param != nil:
		return k.Param(p.name(*l.Param))
	}
	p.fail("unknown level kind")
	return nil
}

func binderInfo(s string) k.BinderInfo {
	switch s {
	case "implicit":
		return k.BinderImplicit
	case "strictImplicit":
		return k.BinderStrictImplicit
	case "instImplicit":
		return k.BinderInstImplicit
	}
	return k.BinderDefault
}

func (p *parser) parseExpr(l *line) k.Expr {
	switch {
	case l.BVar != nil:
		return k.NewBVar(*l.BVar)
	case l.Sort != nil:
		return k.NewSort(p.level(*l.Sort))
	case l.Const != nil:
		ls := make([]k.Level, len(l.Const.Us))
		for j, i := range l.Const.Us {
			ls[j] = p.level(i)
		}
		return k.NewConst(p.name(l.Const.Name), ls)
	case l.App != nil:
		return k.NewApp(p.expr(l.App.Fn), p.expr(l.App.Arg))
	case l.Lam != nil:
		b := l.Lam
		return k.NewLam(p.name(b.Name), p.expr(b.Type), p.expr(b.Body), binderInfo(b.BinderInfo))
	case l.Pi != nil:
		b := l.Pi
		return k.NewPi(p.name(b.Name), p.expr(b.Type), p.expr(b.Body), binderInfo(b.BinderInfo))
	case l.Let != nil:
		b := l.Let
		return k.NewLet(p.name(b.Name), p.expr(b.Type), p.expr(b.Value), p.expr(b.Body))
	case l.Proj != nil:
		return k.NewProj(p.name(l.Proj.TypeName), l.Proj.Idx, p.expr(l.Proj.Struct))
	case l.NatVal != nil:
		n, ok := new(big.Int).SetString(*l.NatVal, 10)
		if !ok || n.Sign() < 0 {
			p.fail("bad natural number literal %q", *l.NatVal)
			return placeholder
		}
		return k.NewNatLit(n)
	case l.StrVal != nil:
		return k.NewStrLit(*l.StrVal)
	case l.MData != nil:
		// Metadata has no logical meaning; keep only the wrapped expression.
		return p.expr(l.MData.Expr)
	}
	p.fail("unknown expression kind")
	return placeholder
}

// ---------------------------------------------------------------------------
// Declarations

func (p *parser) hints(raw json.RawMessage) k.ReducibilityHints {
	var s string
	if json.Unmarshal(raw, &s) == nil {
		switch s {
		case "opaque":
			return k.ReducibilityHints{Kind: k.HintsOpaque}
		case "abbrev":
			return k.ReducibilityHints{Kind: k.HintsAbbrev}
		}
		p.fail("unknown hints %q", s)
		return k.ReducibilityHints{}
	}
	var r struct{ Regular int }
	if err := json.Unmarshal(raw, &r); err != nil {
		p.fail("bad hints: %v", err)
	}
	return k.ReducibilityHints{Kind: k.HintsRegular, Height: r.Regular}
}

func (p *parser) checkSafe(c *constJSON) {
	if c.IsUnsafe || c.Safety == "unsafe" {
		p.fail("%s: unsafe declarations are not supported", p.name(c.Name))
	}
}

func (p *parser) parseDecl(l *line) k.Declaration {
	switch {
	case l.Axiom != nil:
		c := l.Axiom
		p.checkSafe(c)
		return &k.AxiomDecl{Name: p.name(c.Name), LevelParams: p.nameList(c.LevelParams), Type: p.expr(c.Type)}
	case l.Def != nil:
		c := l.Def
		p.checkSafe(c)
		return &k.DefinitionDecl{Name: p.name(c.Name), LevelParams: p.nameList(c.LevelParams),
			Type: p.expr(c.Type), Value: p.expr(c.Value), Hints: p.hints(c.Hints)}
	case l.Thm != nil:
		c := l.Thm
		p.checkSafe(c)
		return &k.TheoremDecl{Name: p.name(c.Name), LevelParams: p.nameList(c.LevelParams),
			Type: p.expr(c.Type), Value: p.expr(c.Value)}
	case l.Opaque != nil:
		c := l.Opaque
		p.checkSafe(c)
		return &k.OpaqueDecl{Name: p.name(c.Name), LevelParams: p.nameList(c.LevelParams),
			Type: p.expr(c.Type), Value: p.expr(c.Value)}
	case l.Quot != nil:
		c := l.Quot
		kind, ok := quotKinds[c.Kind]
		if !ok {
			p.fail("unknown quotient kind %q", c.Kind)
		}
		return &k.QuotDecl{Kind: kind, Name: p.name(c.Name), LevelParams: p.nameList(c.LevelParams), Type: p.expr(c.Type)}
	case l.Inductive != nil:
		return p.parseInductive(l.Inductive)
	default:
		p.fail("unknown line kind")
	}
	return nil
}

var quotKinds = map[string]k.QuotKind{"type": k.QuotType, "ctor": k.QuotMk, "lift": k.QuotLift, "ind": k.QuotInd}

func (p *parser) parseInductive(v *inductiveJSON) k.Declaration {
	d := &k.InductiveDecl{}
	for _, t := range v.Types {
		if t.IsUnsafe {
			p.fail("%s: unsafe declarations are not supported", p.name(t.Name))
		}
		d.Types = append(d.Types, k.InductiveType{Name: p.name(t.Name), LevelParams: p.nameList(t.LevelParams),
			Type: p.expr(t.Type), NumParams: t.NumParams, NumIndices: t.NumIndices, Ctors: p.nameList(t.Ctors),
			NumNested: t.NumNested, IsRec: t.IsRec, IsReflexive: t.IsReflexive})
	}
	for _, c := range v.Ctors {
		d.Ctors = append(d.Ctors, k.ConstructorDecl{Name: p.name(c.Name), LevelParams: p.nameList(c.LevelParams),
			Type: p.expr(c.Type), Inductive: p.name(c.Induct), Idx: c.Cidx, NumParams: c.NumParams,
			NumFields: c.NumFields})
	}
	for _, r := range v.Recs {
		rd := k.RecursorDecl{Name: p.name(r.Name), LevelParams: p.nameList(r.LevelParams), Type: p.expr(r.Type),
			NumParams: r.NumParams, NumIndices: r.NumIndices, NumMotives: r.NumMotives, NumMinors: r.NumMinors,
			K: r.K}
		for _, rule := range r.Rules {
			rd.Rules = append(rd.Rules, k.RecursorRule{Ctor: p.name(rule.Ctor), NumFields: rule.Nfields,
				RHS: p.expr(rule.Rhs)})
		}
		d.Recs = append(d.Recs, rd)
	}
	return d
}
