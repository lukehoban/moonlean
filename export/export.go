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

type parser struct {
	names  []k.Name
	levels []k.Level
	exprs  []k.Expr
	decls  []k.Declaration
}

// Parse reads an export file and returns its declarations in order.
func Parse(r io.Reader) ([]k.Declaration, error) {
	p := &parser{names: []k.Name{""}, levels: []k.Level{k.Zero}}
	sc := bufio.NewScanner(r)
	sc.Buffer(make([]byte, 1<<20), 1<<30)
	line := 0
	for sc.Scan() {
		line++
		if err := p.parseLine(sc.Bytes()); err != nil {
			return nil, fmt.Errorf("line %d: %w", line, err)
		}
	}
	if err := sc.Err(); err != nil {
		return nil, err
	}
	return p.decls, nil
}

type obj map[string]json.RawMessage

func (p *parser) parseLine(b []byte) error {
	var o obj
	if err := json.Unmarshal(b, &o); err != nil {
		return err
	}
	switch {
	case o["meta"] != nil:
		var m struct {
			Format struct{ Version string } `json:"format"`
		}
		if err := json.Unmarshal(o["meta"], &m); err != nil {
			return err
		}
		if !strings.HasPrefix(m.Format.Version, "3.") {
			return fmt.Errorf("unsupported export format version %q", m.Format.Version)
		}
		return nil
	case o["in"] != nil:
		return p.parseName(o)
	case o["il"] != nil:
		return p.parseLevel(o)
	case o["ie"] != nil:
		return p.parseExpr(o)
	}
	return p.parseDecl(o)
}

// set stores v at index i, growing the table as needed.
func set[T any](tbl *[]T, i int, v T) {
	for len(*tbl) <= i {
		var zero T
		*tbl = append(*tbl, zero)
	}
	(*tbl)[i] = v
}

func (p *parser) name(i int) (k.Name, error) {
	if i < 0 || i >= len(p.names) {
		return "", fmt.Errorf("unknown name index %d", i)
	}
	return p.names[i], nil
}

func (p *parser) level(i int) (k.Level, error) {
	if i < 0 || i >= len(p.levels) || p.levels[i] == nil {
		return nil, fmt.Errorf("unknown level index %d", i)
	}
	return p.levels[i], nil
}

func (p *parser) expr(i int) (k.Expr, error) {
	if i < 0 || i >= len(p.exprs) || p.exprs[i] == nil {
		return nil, fmt.Errorf("unknown expression index %d", i)
	}
	return p.exprs[i], nil
}

func (p *parser) nameList(is []int) ([]k.Name, error) {
	ns := make([]k.Name, len(is))
	for j, i := range is {
		n, err := p.name(i)
		if err != nil {
			return nil, err
		}
		ns[j] = n
	}
	return ns, nil
}

func join(pre k.Name, s string) k.Name {
	if pre == "" {
		return k.Name(s)
	}
	return pre + "." + k.Name(s)
}

func (p *parser) parseName(o obj) error {
	var idx int
	if err := json.Unmarshal(o["in"], &idx); err != nil {
		return err
	}
	var v struct {
		Pre int      `json:"pre"`
		Str string   `json:"str"`
		I   *big.Int `json:"i"`
	}
	var n k.Name
	switch {
	case o["str"] != nil:
		if err := json.Unmarshal(o["str"], &v); err != nil {
			return err
		}
		pre, err := p.name(v.Pre)
		if err != nil {
			return err
		}
		n = join(pre, v.Str)
	case o["num"] != nil:
		if err := json.Unmarshal(o["num"], &v); err != nil {
			return err
		}
		pre, err := p.name(v.Pre)
		if err != nil {
			return err
		}
		n = join(pre, v.I.String())
	default:
		return fmt.Errorf("unknown name kind")
	}
	set(&p.names, idx, n)
	return nil
}

func (p *parser) parseLevel(o obj) error {
	var idx int
	if err := json.Unmarshal(o["il"], &idx); err != nil {
		return err
	}
	var l k.Level
	switch {
	case o["succ"] != nil:
		var i int
		if err := json.Unmarshal(o["succ"], &i); err != nil {
			return err
		}
		a, err := p.level(i)
		if err != nil {
			return err
		}
		l = k.Succ(a)
	case o["max"] != nil, o["imax"] != nil:
		raw, mk := o["max"], k.Max
		if raw == nil {
			raw, mk = o["imax"], k.IMax
		}
		var is [2]int
		if err := json.Unmarshal(raw, &is); err != nil {
			return err
		}
		a, err := p.level(is[0])
		if err != nil {
			return err
		}
		b, err := p.level(is[1])
		if err != nil {
			return err
		}
		l = mk(a, b)
	case o["param"] != nil:
		var i int
		if err := json.Unmarshal(o["param"], &i); err != nil {
			return err
		}
		n, err := p.name(i)
		if err != nil {
			return err
		}
		l = k.Param(n)
	default:
		return fmt.Errorf("unknown level kind")
	}
	set(&p.levels, idx, l)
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

type binderJSON struct {
	Name       int    `json:"name"`
	Type       int    `json:"type"`
	Body       int    `json:"body"`
	Value      int    `json:"value"`
	BinderInfo string `json:"binderInfo"`
}

func (p *parser) parseExpr(o obj) error {
	var idx int
	if err := json.Unmarshal(o["ie"], &idx); err != nil {
		return err
	}
	e, err := p.exprBody(o)
	if err != nil {
		return err
	}
	set(&p.exprs, idx, e)
	return nil
}

func (p *parser) exprBody(o obj) (k.Expr, error) {
	switch {
	case o["bvar"] != nil:
		var i int
		if err := json.Unmarshal(o["bvar"], &i); err != nil {
			return nil, err
		}
		return k.NewBVar(i), nil
	case o["sort"] != nil:
		var i int
		if err := json.Unmarshal(o["sort"], &i); err != nil {
			return nil, err
		}
		l, err := p.level(i)
		if err != nil {
			return nil, err
		}
		return k.NewSort(l), nil
	case o["const"] != nil:
		var v struct {
			Name int   `json:"name"`
			Us   []int `json:"us"`
		}
		if err := json.Unmarshal(o["const"], &v); err != nil {
			return nil, err
		}
		n, err := p.name(v.Name)
		if err != nil {
			return nil, err
		}
		ls := make([]k.Level, len(v.Us))
		for j, i := range v.Us {
			if ls[j], err = p.level(i); err != nil {
				return nil, err
			}
		}
		return k.NewConst(n, ls), nil
	case o["app"] != nil:
		var v struct{ Fn, Arg int }
		if err := json.Unmarshal(o["app"], &v); err != nil {
			return nil, err
		}
		f, err := p.expr(v.Fn)
		if err != nil {
			return nil, err
		}
		a, err := p.expr(v.Arg)
		if err != nil {
			return nil, err
		}
		return k.NewApp(f, a), nil
	case o["lam"] != nil, o["forallE"] != nil, o["letE"] != nil:
		raw := o["lam"]
		if raw == nil {
			raw = o["forallE"]
		}
		if raw == nil {
			raw = o["letE"]
		}
		var v binderJSON
		if err := json.Unmarshal(raw, &v); err != nil {
			return nil, err
		}
		n, err := p.name(v.Name)
		if err != nil {
			return nil, err
		}
		ty, err := p.expr(v.Type)
		if err != nil {
			return nil, err
		}
		body, err := p.expr(v.Body)
		if err != nil {
			return nil, err
		}
		switch {
		case o["lam"] != nil:
			return k.NewLam(n, ty, body, binderInfo(v.BinderInfo)), nil
		case o["forallE"] != nil:
			return k.NewPi(n, ty, body, binderInfo(v.BinderInfo)), nil
		}
		val, err := p.expr(v.Value)
		if err != nil {
			return nil, err
		}
		return k.NewLet(n, ty, val, body), nil
	case o["proj"] != nil:
		var v struct {
			TypeName int `json:"typeName"`
			Idx      int `json:"idx"`
			Struct   int `json:"struct"`
		}
		if err := json.Unmarshal(o["proj"], &v); err != nil {
			return nil, err
		}
		n, err := p.name(v.TypeName)
		if err != nil {
			return nil, err
		}
		s, err := p.expr(v.Struct)
		if err != nil {
			return nil, err
		}
		return k.NewProj(n, v.Idx, s), nil
	case o["natVal"] != nil:
		var s string
		if err := json.Unmarshal(o["natVal"], &s); err != nil {
			return nil, err
		}
		n, ok := new(big.Int).SetString(s, 10)
		if !ok || n.Sign() < 0 {
			return nil, fmt.Errorf("bad natural number literal %q", s)
		}
		return k.NewNatLit(n), nil
	case o["strVal"] != nil:
		var s string
		if err := json.Unmarshal(o["strVal"], &s); err != nil {
			return nil, err
		}
		return k.NewStrLit(s), nil
	case o["mdata"] != nil:
		// Metadata has no logical meaning; keep only the wrapped expression.
		var v struct{ Expr int }
		if err := json.Unmarshal(o["mdata"], &v); err != nil {
			return nil, err
		}
		return p.expr(v.Expr)
	}
	return nil, fmt.Errorf("unknown expression kind")
}

// ---------------------------------------------------------------------------
// Declarations

type constJSON struct {
	Name        int             `json:"name"`
	LevelParams []int           `json:"levelParams"`
	Type        int             `json:"type"`
	Value       int             `json:"value"`
	Hints       json.RawMessage `json:"hints"`
	Safety      string          `json:"safety"`
	IsUnsafe    bool            `json:"isUnsafe"`
	Kind        string          `json:"kind"`
}

// header resolves the name, universe parameters and type.
func (p *parser) header(c constJSON) (k.Name, []k.Name, k.Expr, error) {
	n, err := p.name(c.Name)
	if err != nil {
		return "", nil, nil, err
	}
	lps, err := p.nameList(c.LevelParams)
	if err != nil {
		return "", nil, nil, err
	}
	ty, err := p.expr(c.Type)
	return n, lps, ty, err
}

func parseHints(raw json.RawMessage) (k.ReducibilityHints, error) {
	var s string
	if json.Unmarshal(raw, &s) == nil {
		switch s {
		case "opaque":
			return k.ReducibilityHints{Kind: k.HintsOpaque}, nil
		case "abbrev":
			return k.ReducibilityHints{Kind: k.HintsAbbrev}, nil
		}
		return k.ReducibilityHints{}, fmt.Errorf("unknown hints %q", s)
	}
	var r struct{ Regular int }
	if err := json.Unmarshal(raw, &r); err != nil {
		return k.ReducibilityHints{}, err
	}
	return k.ReducibilityHints{Kind: k.HintsRegular, Height: r.Regular}, nil
}

func (p *parser) parseDecl(o obj) error {
	for kind, raw := range o {
		if kind == "inductive" {
			d, err := p.parseInductive(raw)
			if err != nil {
				return err
			}
			p.decls = append(p.decls, d)
			return nil
		}
		var c constJSON
		if err := json.Unmarshal(raw, &c); err != nil {
			return err
		}
		n, lps, ty, err := p.header(c)
		if err != nil {
			return err
		}
		if c.IsUnsafe || c.Safety == "unsafe" {
			return fmt.Errorf("%s: unsafe declarations are not supported", n)
		}
		var value k.Expr
		if kind == "def" || kind == "thm" || kind == "opaque" {
			if value, err = p.expr(c.Value); err != nil {
				return err
			}
		}
		var d k.Declaration
		switch kind {
		case "axiom":
			d = &k.AxiomDecl{Name: n, LevelParams: lps, Type: ty}
		case "def":
			hints, err := parseHints(c.Hints)
			if err != nil {
				return err
			}
			d = &k.DefinitionDecl{Name: n, LevelParams: lps, Type: ty, Value: value, Hints: hints}
		case "thm":
			d = &k.TheoremDecl{Name: n, LevelParams: lps, Type: ty, Value: value}
		case "opaque":
			d = &k.OpaqueDecl{Name: n, LevelParams: lps, Type: ty, Value: value}
		case "quot":
			return fmt.Errorf("%s: quotient types are not supported yet", n)
		default:
			return fmt.Errorf("unknown declaration kind %q", kind)
		}
		p.decls = append(p.decls, d)
		return nil
	}
	return fmt.Errorf("empty line object")
}

func (p *parser) parseInductive(raw json.RawMessage) (k.Declaration, error) {
	var v struct {
		Types []struct {
			constJSON
			NumParams   int   `json:"numParams"`
			NumIndices  int   `json:"numIndices"`
			Ctors       []int `json:"ctors"`
			NumNested   int   `json:"numNested"`
			IsRec       bool  `json:"isRec"`
			IsReflexive bool  `json:"isReflexive"`
		} `json:"types"`
		Ctors []struct {
			constJSON
			Induct    int `json:"induct"`
			Cidx      int `json:"cidx"`
			NumParams int `json:"numParams"`
			NumFields int `json:"numFields"`
		} `json:"ctors"`
		Recs []struct {
			constJSON
			NumParams  int  `json:"numParams"`
			NumIndices int  `json:"numIndices"`
			NumMotives int  `json:"numMotives"`
			NumMinors  int  `json:"numMinors"`
			K          bool `json:"k"`
			Rules      []struct {
				Ctor    int `json:"ctor"`
				Nfields int `json:"nfields"`
				Rhs     int `json:"rhs"`
			} `json:"rules"`
		} `json:"recs"`
	}
	if err := json.Unmarshal(raw, &v); err != nil {
		return nil, err
	}
	d := &k.InductiveDecl{}
	for _, t := range v.Types {
		n, lps, ty, err := p.header(t.constJSON)
		if err != nil {
			return nil, err
		}
		if t.IsUnsafe {
			return nil, fmt.Errorf("%s: unsafe declarations are not supported", n)
		}
		ctors, err := p.nameList(t.Ctors)
		if err != nil {
			return nil, err
		}
		d.Types = append(d.Types, k.InductiveType{Name: n, LevelParams: lps, Type: ty,
			NumParams: t.NumParams, NumIndices: t.NumIndices, Ctors: ctors, NumNested: t.NumNested,
			IsRec: t.IsRec, IsReflexive: t.IsReflexive})
	}
	for _, c := range v.Ctors {
		n, lps, ty, err := p.header(c.constJSON)
		if err != nil {
			return nil, err
		}
		ind, err := p.name(c.Induct)
		if err != nil {
			return nil, err
		}
		d.Ctors = append(d.Ctors, k.ConstructorDecl{Name: n, LevelParams: lps, Type: ty, Inductive: ind,
			Idx: c.Cidx, NumParams: c.NumParams, NumFields: c.NumFields})
	}
	for _, r := range v.Recs {
		n, lps, ty, err := p.header(r.constJSON)
		if err != nil {
			return nil, err
		}
		rd := k.RecursorDecl{Name: n, LevelParams: lps, Type: ty, NumParams: r.NumParams,
			NumIndices: r.NumIndices, NumMotives: r.NumMotives, NumMinors: r.NumMinors, K: r.K}
		for _, rule := range r.Rules {
			ctor, err := p.name(rule.Ctor)
			if err != nil {
				return nil, err
			}
			rhs, err := p.expr(rule.Rhs)
			if err != nil {
				return nil, err
			}
			rd.Rules = append(rd.Rules, k.RecursorRule{Ctor: ctor, NumFields: rule.Nfields, RHS: rhs})
		}
		d.Recs = append(d.Recs, rd)
	}
	return d, nil
}
