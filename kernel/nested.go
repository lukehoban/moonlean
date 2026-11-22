package kernel

import (
	"slices"
	"strconv"
	"strings"
)

// Nested inductive types (Lean: elim_nested_inductive_fn and restore_nested
// in src/kernel/inductive.cpp).
//
// A nested occurrence is an application `I Ds is` of a previously declared
// inductive I whose parameters Ds mention a type being declared, as in
//
//	inductive Tree | node : List Tree → Tree
//
// Each distinct `I Ds` is replaced by an auxiliary type `Iaux As` (As being
// the declaration's parameters) whose constructors are copies of I's with Ds
// substituted for I's parameters, and the same is done for the types mutual
// with I. The result is an ordinary mutual declaration:
//
//	mutual
//	  inductive Tree | node : _nested.List_1 → Tree
//	  inductive _nested.List_1 | nil : _nested.List_1 | cons : Tree → _nested.List_1 → _nested.List_1
//	end
//
// which is checked as usual. Its constructors and recursors are then
// translated back (`_nested.List_1` ~> `List Tree`), and the recursors of the
// auxiliary types are renamed after the first type: Tree.rec_1, Tree.rec_2, ...

const nestedPrefix = "_nested"

// checkNoNestedAux rejects declarations referring to auxiliary types, which
// only exist while checking a nested declaration.
func checkNoNestedAux(n Name, e Expr) {
	isAux := func(n Name) bool { return n == nestedPrefix || strings.HasPrefix(string(n), nestedPrefix+".") }
	if findExpr(e, func(e Expr) bool {
		switch e := e.(type) {
		case *Const:
			return isAux(e.Name)
		case *Proj:
			return isAux(e.StructName)
		}
		return false
	}) {
		fail("invalid declaration %s, it uses the reserved prefix %s", n, nestedPrefix)
	}
}

// nestedAux records that the auxiliary type aux stands for nested, an
// application `I Ds` whose free variables are the parameters of nestedElim.
type nestedAux struct {
	nested Expr
	aux    Name
}

// auxCtor is a constructor of the auxiliary type typ, copied from orig.
type auxCtor struct{ typ, orig Name }

type nestedElim struct {
	env      *Environment
	tc       *TypeChecker // only used to create free variables
	decl     *mutualDecl  // the original types followed by the auxiliary ones
	levels   []Level
	params   []*FVar
	aux      []nestedAux
	auxCtors map[Name]auxCtor
	nextIdx  int
}

// elimNested returns the declaration with nested occurrences replaced by
// auxiliary types. Without nested occurrences, the declaration is unchanged.
func (env *Environment) elimNested(d *mutualDecl) *nestedElim {
	n := &nestedElim{env: env, tc: NewTypeChecker(env, d.lparams), levels: paramLevels(d.lparams),
		auxCtors: map[Name]auxCtor{}, nextIdx: 1,
		decl: &mutualDecl{lparams: d.lparams, nparams: d.nparams, types: append([]indType(nil), d.types...)}}
	n.params, _ = n.openParams(d.types[0].typ)
	// The loop also processes the auxiliary types it appends.
	for i := 0; i < len(n.decl.types); i++ {
		var ctors []ctorDecl
		for _, c := range n.decl.types[i].ctors {
			// Fresh parameters for each constructor keep its binder names and infos.
			as, body := n.openParams(c.typ)
			body = rewrite(body, func(e Expr, _ int) (Expr, bool) { return n.replaceIfNested(as, e) })
			ctors = append(ctors, ctorDecl{c.name, mkPi(as, body)})
		}
		n.decl.types[i].ctors = ctors
	}
	return n
}

// openParams instantiates the declaration's parameters in ty with new free variables.
func (n *nestedElim) openParams(ty Expr) ([]*FVar, Expr) {
	var as []*FVar
	for i := 0; i < n.decl.nparams; i++ {
		pi, ok := ty.(*Pi)
		if !ok {
			fail("invalid inductive datatype declaration, incorrect number of parameters")
		}
		fv := n.tc.newFVar(pi.Name, pi.Type, pi.Info)
		as = append(as, fv)
		ty = Instantiate(pi.Body, fv)
	}
	return as, ty
}

// replaceParams replaces the free variables as by the declaration's params.
func (n *nestedElim) replaceParams(e Expr, as []*FVar) Expr {
	return instantiateRev(abstractFVars(e, as), fvarsToExprs(n.params))
}

// nestedInductive returns I's info if e is a nested occurrence `I Ds is`.
func (n *nestedElim) nestedInductive(e Expr) *ConstantInfo {
	if _, ok := e.(*App); !ok {
		return nil
	}
	fn, args := appHeadConst(e)
	if fn == nil {
		return nil
	}
	info, ok := n.env.Get(fn.Name)
	if !ok || info.Kind != KindInductive || info.Inductive.NumParams > len(args) {
		return nil
	}
	if len(fn.Levels) != len(info.LevelParams) {
		fail("invalid nested inductive datatype %s, incorrect number of universe levels", fn.Name)
	}
	names := n.decl.names()
	isNested, looseBVars := false, false
	for _, a := range args[:info.Inductive.NumParams] {
		looseBVars = looseBVars || a.meta().bvarRange > 0
		isNested = isNested || findExpr(a, func(e Expr) bool {
			c, ok := e.(*Const)
			return ok && slices.Contains(names, c.Name)
		})
	}
	if !isNested {
		return nil
	}
	if looseBVars {
		fail("invalid nested inductive datatype %s, nested inductive datatypes parameters cannot contain local variables", fn.Name)
	}
	return info
}

// instantiateParams strips the first len(args) binders of the Pi e and
// substitutes args for them.
func instantiateParams(e Expr, args []Expr) Expr {
	for range args {
		pi, ok := e.(*Pi)
		if !ok {
			fail("invalid nested inductive datatype, ill-formed declaration")
		}
		e = pi.Body
	}
	return instantiateRev(e, args)
}

// replacePrefix replaces the leading name components p of n by r.
func replacePrefix(n, p, r Name) Name {
	if n == p {
		return r
	}
	if rest, ok := strings.CutPrefix(string(n), string(p)+"."); ok {
		return r + "." + Name(rest)
	}
	return n
}

func (n *nestedElim) uniqueName(base Name) Name {
	for {
		r := base + Name("_"+strconv.Itoa(n.nextIdx))
		n.nextIdx++
		if _, ok := n.env.Get(r); !ok {
			return r
		}
	}
}

// replaceIfNested replaces a nested occurrence `I Ds is` by `Iaux as is`,
// creating Iaux (and auxiliary copies of the types mutual with I) if needed.
func (n *nestedElim) replaceIfNested(as []*FVar, e Expr) (Expr, bool) {
	info := n.nestedInductive(e)
	if info == nil {
		return nil, false
	}
	fn, args := appHeadConst(e)
	np := info.Inductive.NumParams
	ds, indices := args[:np], args[np:]
	auxApp := func(aux Name) Expr {
		return mkApps(mkApps(NewConst(aux, n.levels), fvarsToExprs(as)...), indices...)
	}
	key := n.replaceParams(mkApps(fn, ds...), as)
	for _, a := range n.aux {
		if a.nested == key {
			return auxApp(a.aux), true
		}
	}
	var result Expr
	for _, jName := range info.Inductive.All {
		j, _ := n.env.Get(jName)
		auxName := n.uniqueName(nestedPrefix + "." + jName)
		jds := mkApps(NewConst(jName, fn.Levels), ds...)
		n.aux = append(n.aux, nestedAux{n.replaceParams(jds, as), auxName})
		if jName == fn.Name {
			result = auxApp(auxName)
		}
		// The constructor types still mention J; they are replaced when
		// the main loop reaches the new type.
		copyType := func(c *ConstantInfo) Expr {
			t := InstantiateLevelParams(c.Type, c.LevelParams, fn.Levels)
			return mkPi(as, instantiateParams(t, ds))
		}
		t := indType{name: auxName, typ: copyType(j)}
		for _, cName := range j.Inductive.Ctors {
			c, _ := n.env.Get(cName)
			// A constructor not named J.c keeps its name (as in Lean), and
			// then clashes with the existing constructor when declared.
			auxC := replacePrefix(cName, jName, auxName)
			n.auxCtors[auxC] = auxCtor{auxName, cName}
			t.ctors = append(t.ctors, ctorDecl{auxC, copyType(c)})
		}
		n.decl.types = append(n.decl.types, t)
	}
	return result, true
}

func (n *nestedElim) nestedOf(aux Name) Expr {
	for _, a := range n.aux {
		if a.aux == aux {
			return a.nested
		}
	}
	return nil
}

// restoreNested translates e (a type or rule of the auxiliary declaration,
// starting with binders for the parameters) back to the nested types:
// `Iaux As is` becomes `I Ds is`, `Iaux.c As fields` becomes `I.c Ds fields`,
// and auxiliary recursors are renamed by recNames.
func (n *nestedElim) restoreNested(e Expr, recNames map[Name]Name) Expr {
	_, isPi := e.(*Pi)
	var as []*FVar
	var subst []Expr
	for range n.params {
		b, ok := e.(binder)
		if !ok {
			fail("failed to restore nested inductive types, fewer binders than parameters")
		}
		bb := b.binding()
		fv := n.tc.newFVar(bb.Name, instantiateRev(bb.Type, subst), bb.Info)
		as, subst = append(as, fv), append(subst, fv)
		e = bb.Body
	}
	e = instantiateRev(e, subst)
	np := len(n.params)
	withAs := func(nested Expr) Expr { return instantiateRev(abstractFVars(nested, n.params), subst) }
	var restore func(e Expr) Expr
	restore = func(e Expr) Expr {
		return rewrite(e, func(t Expr, _ int) (Expr, bool) {
			if c, ok := t.(*Const); ok {
				if r, ok := recNames[c.Name]; ok {
					return NewConst(r, c.Levels), true
				}
			}
			fn, args := appHeadConst(t)
			if fn == nil {
				return nil, false
			}
			if nested := n.nestedOf(fn.Name); nested != nil {
				if len(args) < np {
					fail("failed to restore nested inductive types, auxiliary type is not applied to all parameters")
				}
				return mkApps(withAs(nested), restoreAll(restore, args[np:])...), true
			}
			if c, ok := n.auxCtors[fn.Name]; ok {
				if len(args) < np {
					fail("failed to restore nested inductive types, auxiliary constructor is not applied to all parameters")
				}
				i, iArgs := appHeadConst(withAs(n.nestedOf(c.typ)))
				ctor := NewConst(c.orig, i.Levels)
				return mkApps(mkApps(ctor, iArgs...), restoreAll(restore, args[np:])...), true
			}
			return nil, false
		})
	}
	e = restore(e)
	if isPi {
		return mkPi(as, e)
	}
	return mkLam(as, e)
}

func restoreAll(f func(Expr) Expr, es []Expr) []Expr {
	r := make([]Expr, len(es))
	for i, e := range es {
		r[i] = f(e)
	}
	return r
}

// restore translates the constants of the auxiliary declaration (as returned
// by inductiveChecker.run) back to the original declaration d.
func (n *nestedElim) restore(env *Environment, d *mutualDecl, consts []*ConstantInfo) []*ConstantInfo {
	main := d.types[0].name
	recNames := map[Name]Name{}
	for i, t := range n.decl.types[len(d.types):] {
		recNames[t.name+".rec"] = main + Name(".rec_"+strconv.Itoa(i+1))
	}
	var out []*ConstantInfo
	for _, c := range consts {
		switch c.Kind {
		case KindInductive:
			if n.nestedOf(c.Name) != nil {
				continue
			}
			info := *c.Inductive
			info.All = d.names()
			out = append(out, &ConstantInfo{Kind: c.Kind, Name: c.Name, LevelParams: c.LevelParams, Type: c.Type, Inductive: &info})
		case KindConstructor:
			if _, aux := n.auxCtors[c.Name]; aux {
				continue
			}
			out = append(out, &ConstantInfo{Kind: c.Kind, Name: c.Name, LevelParams: c.LevelParams,
				Type: n.restoreNested(c.Type, nil), Ctor: c.Ctor})
		case KindRecursor:
			rec := *c.Rec
			name := c.Name
			if r, ok := recNames[name]; ok {
				// Its major premise is the nested occurrence, and its rules
				// are for the nested type's constructors.
				name = r
				head, _ := appHeadConst(n.nestedOf(rec.Inductive))
				rec.Inductive = head.Name
			}
			rec.Rules = nil
			for _, rule := range c.Rec.Rules {
				ctor := rule.Ctor
				if c, ok := n.auxCtors[ctor]; ok {
					ctor = c.orig
				}
				rec.Rules = append(rec.Rules, RecursorRule{Ctor: ctor, NumFields: rule.NumFields,
					RHS: n.restoreNested(rule.RHS, recNames)})
			}
			out = append(out, &ConstantInfo{Kind: c.Kind, Name: name, LevelParams: c.LevelParams,
				Type: n.restoreNested(c.Type, recNames), Rec: &rec})
		}
	}
	return out
}

// check type checks what restoration produced, in the final environment: the
// nested occurrences `I Ds` (the Ds do not appear in the auxiliary
// declaration, so they were not checked), the constructor types, and the
// recursor types and rules.
func (n *nestedElim) check(env *Environment, d *mutualDecl, consts []*ConstantInfo) {
	tc := NewTypeChecker(env, d.lparams)
	for _, a := range n.aux {
		tc.Infer(a.nested)
	}
	for _, c := range consts {
		tc := NewTypeChecker(env, c.LevelParams)
		switch c.Kind {
		case KindConstructor:
			tc.ensureSort(tc.Infer(c.Type))
		case KindRecursor:
			tc.ensureSort(tc.Infer(c.Type))
			for _, r := range c.Rec.Rules {
				tc.Infer(r.RHS)
			}
		}
	}
}
