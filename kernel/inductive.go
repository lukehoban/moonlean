package kernel

import (
	"slices"
	"strconv"
	"strings"
)

// This file follows Lean's kernel (src/kernel/inductive.cpp): a declaration
// is a group of mutual inductive types sharing their parameters. Nested
// occurrences (like `List Tree` in a constructor of Tree) are first replaced
// by auxiliary types added to the group (see nested.go); the group is then
// checked, its recursors generated, and the nested occurrences restored.

// indType and ctorDecl are an inductive type and constructor to be checked.
type indType struct {
	name  Name
	typ   Expr
	ctors []ctorDecl
}

type ctorDecl struct {
	name Name
	typ  Expr
}

// mutualDecl is a group of mutual inductive types with common universe
// parameters and parameters.
type mutualDecl struct {
	lparams []Name
	nparams int
	types   []indType
}

func (d *mutualDecl) names() []Name {
	ns := make([]Name, len(d.types))
	for i, t := range d.types {
		ns[i] = t.name
	}
	return ns
}

// addInductive checks an inductive declaration, generates the recursors,
// and checks that the exporter's declaration agrees with them.
func (env *Environment) addInductive(d *InductiveDecl) {
	decl := env.mutualDeclOf(d)
	checkDistinct(decl.lparams)
	for _, t := range decl.types {
		checkNoNestedAux(t.name, t.typ)
		for _, c := range t.ctors {
			checkNoNestedAux(c.name, c.typ)
		}
	}
	checkUniformIndOccs(decl)
	nested := env.elimNested(decl)

	// On failure, remove anything this declaration added.
	var added []Name
	ok := false
	defer func() {
		if !ok {
			for _, n := range added {
				delete(env.consts, n)
			}
		}
	}()
	add := func(c *ConstantInfo) {
		env.checkFresh(c.Name)
		env.consts[c.Name] = c
		added = append(added, c.Name)
	}

	ic := &inductiveChecker{env: env, tc: NewTypeChecker(env, decl.lparams), decl: nested.decl,
		numNested: len(nested.aux), add: add}
	consts := ic.run()
	if len(nested.aux) > 0 {
		// The auxiliary types only exist while checking: replace everything
		// by the restored constants.
		consts = nested.restore(env, decl, consts)
		for _, n := range added {
			delete(env.consts, n)
		}
		added = nil
		for _, c := range consts {
			add(c)
		}
		nested.check(env, decl, consts)
	}
	env.checkClaimedInductive(d, consts)
	ok = true
}

// mutualDeclOf checks the shape of the exported declaration and collects the
// constructors of each type.
func (env *Environment) mutualDeclOf(d *InductiveDecl) *mutualDecl {
	if len(d.Types) == 0 {
		fail("empty inductive declaration")
	}
	decl := &mutualDecl{lparams: d.Types[0].LevelParams, nparams: d.Types[0].NumParams}
	ctors := map[Name]ConstructorDecl{}
	for _, c := range d.Ctors {
		if _, dup := ctors[c.Name]; dup {
			fail("duplicate constructor name %s", c.Name)
		}
		ctors[c.Name] = c
	}
	n := 0
	for _, t := range d.Types {
		if !namesEqual(t.LevelParams, decl.lparams) || t.NumParams != decl.nparams {
			fail("inductive types %s and %s have different parameters", d.Types[0].Name, t.Name)
		}
		it := indType{name: t.Name, typ: t.Type}
		for i, cn := range t.Ctors {
			c, ok := ctors[cn]
			if !ok || c.Idx != i || c.Inductive != t.Name || c.NumParams != t.NumParams ||
				!namesEqual(c.LevelParams, t.LevelParams) {
				fail("malformed constructor %s", cn)
			}
			it.ctors = append(it.ctors, ctorDecl{c.Name, c.Type})
			n++
		}
		decl.types = append(decl.types, it)
	}
	if n != len(d.Ctors) {
		fail("constructor list mismatch")
	}
	return decl
}

// checkUniformIndOccs checks that every occurrence of a type being declared
// in a constructor type is applied to the declaration's universe levels and
// parameters (the bound variables of the leading binders). Later phases look
// at constructor types modulo whnf, which could erase a non-uniform occurrence.
// (Lean: check_uniform_ind_occs.)
func checkUniformIndOccs(d *mutualDecl) {
	lvls := paramLevels(d.lparams)
	names := d.names()
	for _, t := range d.types {
		for _, c := range t.ctors {
			rewrite(c.typ, func(e Expr, depth int) (Expr, bool) {
				fn, args := appHeadConst(e)
				if fn == nil || !slices.Contains(names, fn.Name) {
					return nil, false
				}
				// Over-applied: descend, so that the indices are checked too.
				if len(args) > d.nparams {
					return nil, false
				}
				ok := len(args) == d.nparams && depth >= d.nparams && levelsEqual(fn.Levels, lvls)
				for i := 0; ok && i < d.nparams; i++ {
					b, isBVar := args[i].(*BVar)
					ok = isBVar && b.Idx == depth-1-i
				}
				if !ok {
					fail("invalid occurrence of %s in %s: it must be applied to the parameters and universe levels of the declaration", fn.Name, c.name)
				}
				return e, true
			})
		}
	}
}

// ---------------------------------------------------------------------------
// Checking a mutual declaration (Lean: add_inductive_fn)

type inductiveChecker struct {
	env       *Environment
	tc        *TypeChecker
	decl      *mutualDecl
	numNested int
	add       func(*ConstantInfo)

	levels      []Level // the universe parameters as levels
	params      []*FVar
	indConsts   []*Const // each type applied to levels
	nindices    []int
	resultLevel Level // every type lives in Sort resultLevel
	elimLevel   Level
	kTarget     bool
	recInfos    []recInfo
}

// recInfo holds the recursor's binders for one type of the group.
type recInfo struct {
	motive  *FVar
	minors  []*FVar
	indices []*FVar
	major   *FVar
	ctors   []ctorInfo
}

// ctorInfo is a constructor opened with fresh free variables for its fields.
type ctorInfo struct {
	name          Name
	fields        []*FVar
	recFields     []recField
	resultIndices []Expr
}

// recField describes a recursive field `b : Π xs, J params ks` of a
// constructor, where J is the type at index typeIdx of the group.
type recField struct {
	field   *FVar
	xs      []*FVar
	typeIdx int
	indices []Expr
}

// app is the recursive occurrence `b xs`.
func (r recField) app() Expr { return mkApps(r.field, fvarsToExprs(r.xs)...) }

func namesEqual(a, b []Name) bool { return slices.Equal(a, b) }

// paramLevels returns the universe parameters names as levels.
func paramLevels(names []Name) []Level {
	ls := make([]Level, len(names))
	for i, n := range names {
		ls[i] = Param(n)
	}
	return ls
}

// run checks the declaration and adds its types, constructors and
// recursors, which it also returns (in that order).
func (ic *inductiveChecker) run() []*ConstantInfo {
	ic.checkInductiveTypes()
	consts := ic.declareInductiveTypes()
	ic.checkConstructors()
	consts = append(consts, ic.declareConstructors()...)
	ic.initElimLevel()
	ic.initKTarget()
	ic.mkRecInfos()
	consts = append(consts, ic.declareRecursors()...)
	ic.checkRecursors()
	return consts
}

// checkInductiveTypes checks each type `Π (params) (indices), Sort u`: all
// types must have the same parameters and live in the same universe.
func (ic *inductiveChecker) checkInductiveTypes() {
	tc := ic.tc
	ic.levels = paramLevels(ic.decl.lparams)
	for idx, t := range ic.decl.types {
		ic.env.checkFresh(t.name)
		ic.env.checkFresh(t.name + ".rec")
		tc.ensureSort(tc.Infer(t.typ))
		ty := tc.whnf(t.typ)
		i, nindices := 0, 0
		for pi, ok := ty.(*Pi); ok; pi, ok = ty.(*Pi) {
			switch {
			case i < ic.decl.nparams && idx == 0:
				fv := tc.newFVar(pi.Name, pi.Type, pi.Info)
				ic.params = append(ic.params, fv)
				ty = Instantiate(pi.Body, fv)
				i++
			case i < ic.decl.nparams:
				if !tc.IsDefEq(pi.Type, ic.params[i].Type) {
					fail("parameters of all inductive datatypes must match")
				}
				ty = Instantiate(pi.Body, ic.params[i])
				i++
			default:
				ty = Instantiate(pi.Body, tc.newFVar(pi.Name, pi.Type, pi.Info))
				nindices++
			}
			ty = tc.whnf(ty)
		}
		if i != ic.decl.nparams {
			fail("number of parameters mismatch in inductive datatype declaration")
		}
		l := tc.ensureSort(ty)
		if idx == 0 {
			ic.resultLevel = l
		} else if !LevelEquiv(l, ic.resultLevel) {
			fail("mutually inductive types must live in the same universe")
		}
		ic.indConsts = append(ic.indConsts, NewConst(t.name, ic.levels).(*Const))
		ic.nindices = append(ic.nindices, nindices)
	}
}

func (ic *inductiveChecker) isIndOcc(e Expr) bool {
	c, ok := e.(*Const)
	return ok && slices.ContainsFunc(ic.indConsts, func(i *Const) bool { return i.Name == c.Name })
}

// hasIndOcc reports whether a type being declared occurs in e.
func (ic *inductiveChecker) hasIndOcc(e Expr) bool {
	return findExpr(e, ic.isIndOcc)
}

// isRec reports whether a type being declared occurs in a constructor field.
func (ic *inductiveChecker) isRec() bool {
	for _, t := range ic.decl.types {
		for _, c := range t.ctors {
			for pi, ok := c.typ.(*Pi); ok; pi, ok = pi.Body.(*Pi) {
				if ic.hasIndOcc(pi.Type) {
					return true
				}
			}
		}
	}
	return false
}

// isReflexive reports whether some constructor has a field that is a
// function returning a type being declared.
func (ic *inductiveChecker) isReflexive() bool {
	for _, t := range ic.decl.types {
		for _, c := range t.ctors {
			for pi, ok := c.typ.(*Pi); ok; pi, ok = pi.Body.(*Pi) {
				if _, isPi := pi.Type.(*Pi); isPi && ic.hasIndOcc(pi.Type) {
					return true
				}
			}
		}
	}
	return false
}

func (ic *inductiveChecker) declareInductiveTypes() []*ConstantInfo {
	isRec, isReflexive := ic.isRec(), ic.isReflexive()
	var cs []*ConstantInfo
	for i, t := range ic.decl.types {
		var ctors []Name
		for _, c := range t.ctors {
			ctors = append(ctors, c.name)
		}
		c := &ConstantInfo{Kind: KindInductive, Name: t.name, LevelParams: ic.decl.lparams, Type: t.typ,
			Inductive: &InductiveInfo{NumParams: ic.decl.nparams, NumIndices: ic.nindices[i], All: ic.decl.names(),
				Ctors: ctors, NumNested: ic.numNested, IsRec: isRec, IsReflexive: isReflexive}}
		ic.add(c)
		cs = append(cs, c)
	}
	return cs
}

// isValidIndAppAt reports whether e is `I params indices` for the type I at
// index i, with the indices not mentioning any type being declared.
func (ic *inductiveChecker) isValidIndAppAt(e Expr, i int) bool {
	f, args := getAppArgs(e)
	if f != Expr(ic.indConsts[i]) || len(args) != ic.decl.nparams+ic.nindices[i] {
		return false
	}
	for j, a := range args {
		if j < ic.decl.nparams {
			if a != Expr(ic.params[j]) {
				return false
			}
		} else if ic.hasIndOcc(a) {
			return false
		}
	}
	return true
}

// isValidIndApp returns the index of the type e is a valid application of, or -1.
func (ic *inductiveChecker) isValidIndApp(e Expr) int {
	for i := range ic.decl.types {
		if ic.isValidIndAppAt(e, i) {
			return i
		}
	}
	return -1
}

// isRecArgument returns the index of the type if ty is `Π xs, J params ks`
// for a type J being declared, or -1.
func (ic *inductiveChecker) isRecArgument(ty Expr) int {
	tc := ic.tc
	ty = tc.whnf(ty)
	for pi, ok := ty.(*Pi); ok; pi, ok = ty.(*Pi) {
		ty = tc.whnf(Instantiate(pi.Body, tc.newFVar(pi.Name, pi.Type, pi.Info)))
	}
	return ic.isValidIndApp(ty)
}

// checkPositivity checks that the types being declared occur only strictly
// positively in the type of field #i of constructor ctor.
func (ic *inductiveChecker) checkPositivity(ty Expr, ctor Name, i int) {
	tc := ic.tc
	ty = tc.whnf(ty)
	if !ic.hasIndOcc(ty) {
		return
	}
	if pi, ok := ty.(*Pi); ok {
		if ic.hasIndOcc(pi.Type) {
			fail("arg #%d of %s has a non positive occurrence of the datatypes being declared", i+1, ctor)
		}
		ic.checkPositivity(Instantiate(pi.Body, tc.newFVar(pi.Name, pi.Type, pi.Info)), ctor, i)
		return
	}
	if ic.isValidIndApp(ty) < 0 {
		fail("arg #%d of %s contains a non valid occurrence of the datatypes being declared", i+1, ctor)
	}
}

// checkConstructors checks that each constructor is well typed, takes the
// declaration's parameters, has fields in acceptable universes that mention
// the types only positively, and returns its type.
func (ic *inductiveChecker) checkConstructors() {
	tc := ic.tc
	zeroResult := isZeroLevel(simplify(ic.resultLevel))
	for idx, t := range ic.decl.types {
		for _, c := range t.ctors {
			ic.env.checkFresh(c.name)
			tc.ensureSort(tc.Infer(c.typ))
			ty := c.typ
			i := 0
			for pi, ok := ty.(*Pi); ok; pi, ok = ty.(*Pi) {
				if i < ic.decl.nparams {
					if !tc.IsDefEq(pi.Type, ic.params[i].Type) {
						fail("arg #%d of %s does not match the inductive datatype's parameters", i+1, c.name)
					}
					ty = Instantiate(pi.Body, ic.params[i])
				} else {
					l := tc.ensureSort(tc.Infer(pi.Type))
					if !(LevelLeq(l, ic.resultLevel) || zeroResult) {
						fail("universe level of type_of(arg #%d) of %s is too big for the corresponding inductive datatype", i+1, c.name)
					}
					ic.checkPositivity(pi.Type, c.name, i)
					ty = Instantiate(pi.Body, tc.newFVar(pi.Name, pi.Type, pi.Info))
				}
				i++
			}
			if !ic.isValidIndAppAt(ty, idx) {
				fail("invalid return type for %s", c.name)
			}
		}
	}
}

func (ic *inductiveChecker) declareConstructors() []*ConstantInfo {
	var cs []*ConstantInfo
	for _, t := range ic.decl.types {
		for i, c := range t.ctors {
			arity := 0
			for pi, ok := c.typ.(*Pi); ok; pi, ok = pi.Body.(*Pi) {
				arity++
			}
			ci := &ConstantInfo{Kind: KindConstructor, Name: c.name, LevelParams: ic.decl.lparams, Type: c.typ,
				Ctor: &ConstructorInfo{Inductive: t.name, Idx: i, NumParams: ic.decl.nparams, NumFields: arity - ic.decl.nparams}}
			ic.add(ci)
			cs = append(cs, ci)
		}
	}
	return cs
}

// elimOnlyAtUniverseZero reports whether the recursors may only eliminate
// into Prop. An inductive predicate may eliminate into any universe only if
// it is not mutual, has at most one constructor, and every non-proof field of
// that constructor appears in the result indices (e.g. Eq, And).
func (ic *inductiveChecker) elimOnlyAtUniverseZero() bool {
	tc := ic.tc
	if isNotZero(ic.resultLevel) {
		return false
	}
	if len(ic.decl.types) > 1 {
		return true
	}
	ctors := ic.decl.types[0].ctors
	if len(ctors) != 1 {
		return len(ctors) > 1
	}
	ty := ctors[0].typ
	var toCheck []Expr // fields that must occur in the result type
	for i := 0; ; i++ {
		pi, ok := ty.(*Pi)
		if !ok {
			break
		}
		fv := tc.newFVar(pi.Name, pi.Type, pi.Info)
		if i >= ic.decl.nparams && !isZeroLevel(simplify(tc.ensureSort(tc.Infer(pi.Type)))) {
			toCheck = append(toCheck, fv)
		}
		ty = Instantiate(pi.Body, fv)
	}
	_, resultArgs := getAppArgs(ty)
	for _, f := range toCheck {
		if !slices.Contains(resultArgs, f) {
			return true
		}
	}
	return false
}

// initElimLevel picks the universe the motives eliminate into: Prop, or a
// fresh universe parameter u (u_1, u_2, ... if u is taken).
func (ic *inductiveChecker) initElimLevel() {
	if ic.elimOnlyAtUniverseZero() {
		ic.elimLevel = Zero
		return
	}
	u := Name("u")
	for i := 1; slices.Contains(ic.decl.lparams, u); i++ {
		u = Name("u_" + strconv.Itoa(i))
	}
	ic.elimLevel = Param(u)
}

// initKTarget: K-like reduction applies to a non-mutual inductive predicate
// with one constructor that has no fields (e.g. Eq).
func (ic *inductiveChecker) initKTarget() {
	types := ic.decl.types
	ic.kTarget = len(types) == 1 && isZeroLevel(simplify(ic.resultLevel)) && len(types[0].ctors) == 1
	if !ic.kTarget {
		return
	}
	n := 0
	for pi, ok := types[0].ctors[0].typ.(*Pi); ok; pi, ok = pi.Body.(*Pi) {
		n++
	}
	ic.kTarget = n == ic.decl.nparams
}

// indIndices splits a valid `J params indices` into J's index and indices.
func (ic *inductiveChecker) indIndices(e Expr) (int, []Expr) {
	i := ic.isValidIndApp(e)
	if i < 0 {
		fail("unexpected occurrence of an inductive type: %s", ExprString(e))
	}
	_, args := getAppArgs(e)
	return i, args[ic.decl.nparams:]
}

// openCtor opens constructor c's fields and finds its recursive fields.
func (ic *inductiveChecker) openCtor(c ctorDecl) (ctorInfo, int) {
	tc := ic.tc
	info := ctorInfo{name: c.name}
	ty := tc.instantiatePis(c.typ, fvarsToExprs(ic.params), nil)
	for pi, ok := ty.(*Pi); ok; pi, ok = ty.(*Pi) {
		fv := tc.newFVar(pi.Name, pi.Type, pi.Info)
		info.fields = append(info.fields, fv)
		if ic.isRecArgument(pi.Type) >= 0 {
			r := recField{field: fv}
			fty := tc.whnf(fv.Type)
			for fpi, ok := fty.(*Pi); ok; fpi, ok = fty.(*Pi) {
				x := tc.newFVar(fpi.Name, fpi.Type, fpi.Info)
				r.xs = append(r.xs, x)
				fty = tc.whnf(Instantiate(fpi.Body, x))
			}
			r.typeIdx, r.indices = ic.indIndices(fty)
			info.recFields = append(info.recFields, r)
		}
		ty = Instantiate(pi.Body, fv)
	}
	idx, indices := ic.indIndices(ty)
	info.resultIndices = indices
	return info, idx
}

// mkRecInfos builds, for each type of the group, the motive, the indices and
// major premise, and one minor premise per constructor:
//
//	motive_I : Π (indices) (t : I params indices), Sort elimLevel
//	minor_c  : Π (fields) (ihs), motive_I idx_c (c params fields)
//
// where each ih for a recursive field `b : Π xs, J params ks` has type
// `Π xs, motive_J ks (b xs)`.
func (ic *inductiveChecker) mkRecInfos() {
	tc := ic.tc
	params := fvarsToExprs(ic.params)
	for i, t := range ic.decl.types {
		var info recInfo
		ty := tc.whnf(tc.instantiatePis(t.typ, params, nil))
		for pi, ok := ty.(*Pi); ok; pi, ok = ty.(*Pi) {
			fv := tc.newFVar(pi.Name, pi.Type, pi.Info)
			info.indices = append(info.indices, fv)
			ty = tc.whnf(Instantiate(pi.Body, fv))
		}
		info.major = tc.newFVar("t", mkApps(ic.indConsts[i], slices.Concat(params, fvarsToExprs(info.indices))...), BinderDefault)
		motiveName := Name("motive")
		if len(ic.decl.types) > 1 {
			motiveName += Name("_" + strconv.Itoa(i+1))
		}
		motiveType := mkPi(slices.Concat(info.indices, []*FVar{info.major}), NewSort(ic.elimLevel))
		info.motive = tc.newFVar(motiveName, motiveType, BinderImplicit)
		ic.recInfos = append(ic.recInfos, info)
	}
	for i, t := range ic.decl.types {
		for _, c := range t.ctors {
			ci, idx := ic.openCtor(c)
			var ihs []*FVar
			for _, r := range ci.recFields {
				ihType := mkPi(r.xs, mkApps(ic.recInfos[r.typeIdx].motive, slices.Concat(r.indices, []Expr{r.app()})...))
				ihs = append(ihs, tc.newFVar(r.field.Name+"_ih", ihType, BinderDefault))
			}
			ctorApp := mkApps(NewConst(c.name, ic.levels), slices.Concat(params, fvarsToExprs(ci.fields))...)
			minorType := mkPi(slices.Concat(ci.fields, ihs),
				mkApps(ic.recInfos[idx].motive, slices.Concat(ci.resultIndices, []Expr{ctorApp})...))
			minorName := strings.TrimPrefix(string(c.name), string(t.name)+".")
			ic.recInfos[i].minors = append(ic.recInfos[i].minors, tc.newFVar(Name(minorName), minorType, BinderDefault))
			ic.recInfos[i].ctors = append(ic.recInfos[i].ctors, ci)
		}
	}
}

func (ic *inductiveChecker) recLevelParams() []Name {
	if p, ok := ic.elimLevel.(*LevelParam); ok {
		return slices.Concat([]Name{p.Name}, ic.decl.lparams)
	}
	return ic.decl.lparams
}

// motivesAndMinors returns all motives and all minor premises of the group.
func (ic *inductiveChecker) motivesAndMinors() (motives, minors []*FVar) {
	for _, info := range ic.recInfos {
		motives = append(motives, info.motive)
		minors = append(minors, info.minors...)
	}
	return motives, minors
}

// declareRecursors adds one recursor per type I of the group:
//
//	I.rec : Π (params) (motives) (minors) (indices) (t : I params indices), motive_I indices t
//
// with one rule per constructor c of I:
//
//	I.rec params motives minors idx_c (c params fields) ~> minor_c fields ihs
//
// where each ih for a recursive field b is `fun xs => J.rec params motives minors ks (b xs)`.
func (ic *inductiveChecker) declareRecursors() []*ConstantInfo {
	motives, minors := ic.motivesAndMinors()
	prefix := slices.Concat(ic.params, motives, minors) // the arguments shared by every rule
	recLevels := paramLevels(ic.recLevelParams())
	var cs []*ConstantInfo
	minorIdx := 0
	for i, info := range ic.recInfos {
		recType := mkPi(slices.Concat(prefix, info.indices, []*FVar{info.major}),
			mkApps(info.motive, slices.Concat(fvarsToExprs(info.indices), []Expr{info.major})...))
		var rules []RecursorRule
		for _, c := range info.ctors {
			var ihs []Expr
			for _, r := range c.recFields {
				rec := NewConst(ic.decl.types[r.typeIdx].name+".rec", recLevels)
				ihs = append(ihs, mkLam(r.xs, mkApps(rec, slices.Concat(fvarsToExprs(prefix), r.indices, []Expr{r.app()})...)))
			}
			rhs := mkLam(slices.Concat(prefix, c.fields), mkApps(minors[minorIdx], slices.Concat(fvarsToExprs(c.fields), ihs)...))
			rules = append(rules, RecursorRule{Ctor: c.name, NumFields: len(c.fields), RHS: rhs})
			minorIdx++
		}
		t := ic.decl.types[i]
		rec := &ConstantInfo{Kind: KindRecursor, Name: t.name + ".rec", LevelParams: ic.recLevelParams(), Type: recType,
			Rec: &RecursorInfo{Inductive: t.name, NumParams: ic.decl.nparams, NumIndices: ic.nindices[i],
				NumMotives: len(motives), NumMinors: len(minors), Rules: rules, K: ic.kTarget}}
		ic.add(rec)
		cs = append(cs, rec)
	}
	return cs
}

// checkRecursors defensively checks the generated recursors: their types are
// well typed and each rule is type preserving (the recursor applied to a
// constructor has the same type as its reduct). (Lean: check_recursors.)
func (ic *inductiveChecker) checkRecursors() {
	tc := NewTypeChecker(ic.env, ic.recLevelParams())
	motives, minors := ic.motivesAndMinors()
	params := fvarsToExprs(ic.params)
	for i, info := range ic.recInfos {
		name := ic.decl.types[i].name + ".rec"
		recInfo, _ := ic.env.Get(name)
		tc.ensureSort(tc.Infer(recInfo.Type))
		rec := NewConst(name, paramLevels(ic.recLevelParams()))
		pre := mkApps(rec, slices.Concat(params, fvarsToExprs(motives), fvarsToExprs(minors))...)
		for _, c := range info.ctors {
			ctorApp := mkApps(NewConst(c.name, ic.levels), slices.Concat(params, fvarsToExprs(c.fields))...)
			lhs := mkApps(pre, slices.Concat(c.resultIndices, []Expr{ctorApp})...)
			if !tc.IsDefEq(tc.Infer(tc.whnf(lhs)), tc.Infer(lhs)) {
				fail("generated recursor computation rule for %s is not type-preserving", c.name)
			}
		}
	}
}

// ---------------------------------------------------------------------------
// Comparing with the exporter's declaration

// checkClaimedInductive compares the exported declaration with the checked
// constants (types, constructors and recursors, as returned by run/restore).
func (env *Environment) checkClaimedInductive(d *InductiveDecl, consts []*ConstantInfo) {
	byName := map[Name]*ConstantInfo{}
	nrecs := 0
	for _, c := range consts {
		byName[c.Name] = c
		if c.Kind == KindRecursor {
			nrecs++
		}
	}
	for _, t := range d.Types {
		i := byName[t.Name].Inductive
		if t.NumIndices != i.NumIndices || t.NumNested != i.NumNested || t.IsRec != i.IsRec || t.IsReflexive != i.IsReflexive {
			fail("%s: numIndices/numNested/isRec/isReflexive do not match", t.Name)
		}
	}
	for _, c := range d.Ctors {
		ci := byName[c.Name]
		if c.NumFields != ci.Ctor.NumFields {
			fail("constructor %s has %d fields, expected %d", c.Name, ci.Ctor.NumFields, c.NumFields)
		}
		if c.Type != ci.Type && !NewTypeChecker(env, c.LevelParams).IsDefEq(c.Type, ci.Type) {
			fail("constructor %s does not match its restored type", c.Name)
		}
	}
	if len(d.Recs) != nrecs {
		fail("expected %d recursors, got %d", nrecs, len(d.Recs))
	}
	seen := map[Name]bool{}
	for _, claimed := range d.Recs {
		rec, ok := byName[claimed.Name]
		if !ok || rec.Kind != KindRecursor {
			fail("unexpected recursor %s", claimed.Name)
		}
		if seen[claimed.Name] {
			fail("duplicate recursor %s", claimed.Name)
		}
		seen[claimed.Name] = true
		env.checkClaimedRecursor(rec, claimed)
	}
}

// checkClaimedRecursor compares the exporter's recursor to the generated one.
func (env *Environment) checkClaimedRecursor(rec *ConstantInfo, claimed RecursorDecl) {
	r := rec.Rec
	if !namesEqual(claimed.LevelParams, rec.LevelParams) ||
		claimed.NumParams != r.NumParams || claimed.NumIndices != r.NumIndices ||
		claimed.NumMotives != r.NumMotives || claimed.NumMinors != r.NumMinors ||
		claimed.K != r.K || len(claimed.Rules) != len(r.Rules) {
		fail("recursor %s does not match the generated recursor", rec.Name)
	}
	tc := NewTypeChecker(env, rec.LevelParams)
	if !tc.IsDefEq(claimed.Type, rec.Type) {
		fail("recursor %s has type\n  %s\nexpected\n  %s", rec.Name, ExprString(claimed.Type), ExprString(rec.Type))
	}
	for i, rule := range r.Rules {
		cr := claimed.Rules[i]
		if cr.Ctor != rule.Ctor || cr.NumFields != rule.NumFields || !tc.IsDefEq(cr.RHS, rule.RHS) {
			fail("recursor rule for %s does not match the generated rule", rule.Ctor)
		}
	}
}
