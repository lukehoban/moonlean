package kernel

import (
	"slices"
	"strings"
)

// addInductive checks an inductive type and its constructors, generates the
// recursor, and checks that the exporter's recursor agrees with it.
//
// Only single (non-mutual), non-nested inductive types are supported so far.
func (env *Environment) addInductive(d *InductiveDecl) {
	if len(d.Types) != 1 || len(d.Recs) != 1 {
		fail("mutual inductive types are not supported yet")
	}
	ind := d.Types[0]
	if ind.NumNested != 0 {
		fail("nested inductive types are not supported yet")
	}
	env.checkFresh(ind.Name)
	checkDistinct(ind.LevelParams)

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

	ic := &inductiveChecker{env: env, tc: NewTypeChecker(env, ind.LevelParams), ind: ind}
	ic.checkType()
	add(&ConstantInfo{Kind: KindInductive, Name: ind.Name, LevelParams: ind.LevelParams, Type: ind.Type,
		Inductive: &InductiveInfo{NumParams: ind.NumParams, NumIndices: ind.NumIndices, Ctors: ind.Ctors, IsRec: ind.IsRec}})

	if len(d.Ctors) != len(ind.Ctors) {
		fail("constructor list mismatch")
	}
	for i, c := range d.Ctors {
		if c.Name != ind.Ctors[i] || c.Idx != i || c.Inductive != ind.Name || c.NumParams != ind.NumParams ||
			!namesEqual(c.LevelParams, ind.LevelParams) {
			fail("malformed constructor %s", c.Name)
		}
		ic.checkCtor(c)
		add(&ConstantInfo{Kind: KindConstructor, Name: c.Name, LevelParams: c.LevelParams, Type: c.Type,
			Ctor: &ConstructorInfo{Inductive: ind.Name, Idx: i, NumParams: c.NumParams, NumFields: c.NumFields}})
	}
	if ic.isRec != ind.IsRec || ic.isReflexive != ind.IsReflexive {
		fail("isRec/isReflexive flags do not match")
	}

	claimed := d.Recs[0]
	rec := ic.mkRecursor(claimed)
	add(rec)
	ic.checkClaimedRecursor(rec, claimed)
	ok = true
}

type inductiveChecker struct {
	env *Environment
	tc  *TypeChecker
	ind InductiveType

	params      []*FVar
	resultLevel Level // the inductive lives in Sort resultLevel
	ctors       []ctorInfo
	isRec       bool
	isReflexive bool
}

type ctorInfo struct {
	name          Name
	fields        []*FVar
	fieldLevels   []Level
	resultIndices []Expr
}

func namesEqual(a, b []Name) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

// paramLevels returns the universe parameters names as levels.
func paramLevels(names []Name) []Level {
	ls := make([]Level, len(names))
	for i, n := range names {
		ls[i] = Param(n)
	}
	return ls
}

// checkType checks `Π (params) (indices), Sort u` and records params and u.
func (ic *inductiveChecker) checkType() {
	tc := ic.tc
	tc.ensureSort(tc.Infer(ic.ind.Type))
	ty := ic.ind.Type
	for i := 0; i < ic.ind.NumParams+ic.ind.NumIndices; i++ {
		pi, ok := tc.whnf(ty).(*Pi)
		if !ok {
			fail("type of %s has fewer binders than params + indices", ic.ind.Name)
		}
		fv := tc.newFVar(pi.Name, pi.Type, pi.Info)
		if i < ic.ind.NumParams {
			ic.params = append(ic.params, fv)
		}
		ty = Instantiate(pi.Body, fv)
	}
	s, ok := tc.whnf(ty).(*Sort)
	if !ok {
		fail("type of %s does not end in a Sort", ic.ind.Name)
	}
	ic.resultLevel = s.Level
}

// isValidIndApp checks that e is `I params indices` with I's own universe
// parameters, exactly the inductive's parameters, and indices not mentioning I.
func (ic *inductiveChecker) isValidIndApp(e Expr) bool {
	c, args := appHeadConst(e)
	if c == nil || c.Name != ic.ind.Name || len(args) != ic.ind.NumParams+ic.ind.NumIndices {
		return false
	}
	if len(c.Levels) != len(ic.ind.LevelParams) {
		return false
	}
	for i, l := range c.Levels {
		if p, ok := l.(*LevelParam); !ok || p.Name != ic.ind.LevelParams[i] {
			return false
		}
	}
	for i, a := range args {
		if i < ic.ind.NumParams {
			if fv, ok := a.(*FVar); !ok || fv.ID != ic.params[i].ID {
				return false
			}
		} else if occursConst(ic.ind.Name, a) {
			return false
		}
	}
	return true
}

func (ic *inductiveChecker) checkCtor(c ConstructorDecl) {
	tc := ic.tc
	tc.ensureSort(tc.Infer(c.Type))
	ty := c.Type
	for i := 0; i < ic.ind.NumParams; i++ {
		pi, ok := ty.(*Pi)
		if !ok || !tc.IsDefEq(pi.Type, ic.params[i].Type) {
			fail("constructor %s parameters do not match the inductive's", c.Name)
		}
		ty = Instantiate(pi.Body, ic.params[i])
	}
	info := ctorInfo{name: c.Name}
	for pi, ok := ty.(*Pi); ok; pi, ok = ty.(*Pi) {
		l := tc.ensureSort(tc.Infer(pi.Type))
		if !(isZeroLevel(simplify(ic.resultLevel)) || LevelLeq(l, ic.resultLevel)) {
			fail("universe level of field %s of %s is too big for the inductive type", pi.Name, c.Name)
		}
		if ic.checkPositivity(pi.Type, c.Name) {
			ic.isRec = true
			if _, isPi := tc.whnf(pi.Type).(*Pi); isPi {
				ic.isReflexive = true
			}
		}
		fv := tc.newFVar(pi.Name, pi.Type, pi.Info)
		info.fields = append(info.fields, fv)
		info.fieldLevels = append(info.fieldLevels, l)
		ty = Instantiate(pi.Body, fv)
	}
	if len(info.fields) != c.NumFields {
		fail("constructor %s has %d fields, expected %d", c.Name, len(info.fields), c.NumFields)
	}
	if !ic.isValidIndApp(ty) {
		fail("constructor %s must return %s applied to its parameters", c.Name, ic.ind.Name)
	}
	_, args := getAppArgs(ty)
	info.resultIndices = args[ic.ind.NumParams:]
	ic.ctors = append(ic.ctors, info)
}

// checkPositivity checks that the inductive occurs only strictly positively
// in a field type, and reports whether the field is recursive.
func (ic *inductiveChecker) checkPositivity(ty Expr, ctor Name) bool {
	tc := ic.tc
	ty = tc.whnf(ty)
	if !occursConst(ic.ind.Name, ty) {
		return false
	}
	if pi, ok := ty.(*Pi); ok {
		if occursConst(ic.ind.Name, pi.Type) {
			fail("%s occurs in a non-positive position in constructor %s", ic.ind.Name, ctor)
		}
		return ic.checkPositivity(Instantiate(pi.Body, tc.newFVar(pi.Name, pi.Type, pi.Info)), ctor)
	}
	if ic.isValidIndApp(ty) {
		return true
	}
	fail("invalid occurrence of %s in constructor %s (nested inductives are not supported yet)", ic.ind.Name, ctor)
	return false
}

// elimOnlyAtUniverseZero reports whether the recursor may only eliminate into
// Prop. A Prop-valued inductive may eliminate into any universe only if it
// has at most one constructor and every non-proof field of that constructor
// appears in the result indices (e.g. Eq, And).
func (ic *inductiveChecker) elimOnlyAtUniverseZero() bool {
	if isNotZero(ic.resultLevel) {
		return false
	}
	if len(ic.ctors) > 1 {
		return true
	}
	if len(ic.ctors) == 0 {
		return false
	}
	c := ic.ctors[0]
	for i, f := range c.fields {
		if isZeroLevel(simplify(c.fieldLevels[i])) {
			continue
		}
		found := false
		for _, a := range c.resultIndices {
			if fv, ok := a.(*FVar); ok && fv.ID == f.ID {
				found = true
			}
		}
		if !found {
			return true
		}
	}
	return false
}

// recField describes a recursive field `b : Π xs, I params ks` of a constructor.
type recField struct {
	field   *FVar
	xs      []*FVar
	indices []Expr
}

// app is the recursive occurrence `b xs`.
func (r recField) app() Expr { return mkApps(r.field, fvarsToExprs(r.xs)...) }

func (ic *inductiveChecker) recFields(c ctorInfo) []recField {
	tc := ic.tc
	var rs []recField
	for _, f := range c.fields {
		if !ic.checkPositivity(f.Type, c.name) {
			continue
		}
		r := recField{field: f}
		ty := tc.whnf(f.Type)
		for pi, ok := ty.(*Pi); ok; pi, ok = ty.(*Pi) {
			x := tc.newFVar(pi.Name, pi.Type, pi.Info)
			r.xs = append(r.xs, x)
			ty = tc.whnf(Instantiate(pi.Body, x))
		}
		_, args := getAppArgs(ty)
		r.indices = args[ic.ind.NumParams:]
		rs = append(rs, r)
	}
	return rs
}

// mkRecursor builds I.rec:
//
//	I.rec : Π (params) {motive : Π (indices) (t : I params indices), Sort u}
//	          (minor_c : Π (fields) (ihs), motive idx_c (c params fields))...
//	          (indices) (t : I params indices), motive indices t
//
// with one rule per constructor c:
//
//	I.rec params motive minors idx_c (c params fields) ~> minor_c fields ihs
//
// where each ih for a recursive field b is `fun xs => I.rec ... (b xs)`.
func (ic *inductiveChecker) mkRecursor(claimed RecursorDecl) *ConstantInfo {
	tc := ic.tc
	ind := ic.ind
	recName := ind.Name + ".rec"
	if claimed.Name != recName {
		fail("unexpected recursor name %s", claimed.Name)
	}

	// The universe the motive eliminates into.
	var elimLevel Level = Zero
	recLevelParams := ind.LevelParams
	if !ic.elimOnlyAtUniverseZero() {
		if len(claimed.LevelParams) != len(ind.LevelParams)+1 {
			fail("recursor %s should have an extra universe parameter", recName)
		}
		u := claimed.LevelParams[0]
		for _, n := range ind.LevelParams {
			if n == u {
				fail("recursor universe parameter %s clashes with the inductive's", u)
			}
		}
		elimLevel = Param(u)
		recLevelParams = slices.Concat([]Name{u}, ind.LevelParams)
	}
	params := fvarsToExprs(ic.params)

	// motive : Π (indices) (t : I params indices), Sort elimLevel
	ty := tc.instantiatePis(ind.Type, params, nil)
	var indices []*FVar
	for i := 0; i < ind.NumIndices; i++ {
		pi := tc.ensurePi(ty)
		fv := tc.newFVar(pi.Name, pi.Type, BinderImplicit)
		indices = append(indices, fv)
		ty = Instantiate(pi.Body, fv)
	}
	indLevels := paramLevels(ind.LevelParams)
	indApp := mkApps(NewConst(ind.Name, indLevels), slices.Concat(params, fvarsToExprs(indices))...)
	major := tc.newFVar("t", indApp, BinderDefault)
	motive := tc.newFVar("motive", mkPi(slices.Concat(indices, []*FVar{major}), NewSort(elimLevel)), BinderImplicit)

	// One minor premise per constructor.
	var minors []*FVar
	var recFields [][]recField
	for _, c := range ic.ctors {
		rfs := ic.recFields(c)
		recFields = append(recFields, rfs)
		var ihs []*FVar
		for _, r := range rfs {
			ihType := mkPi(r.xs, mkApps(motive, slices.Concat(r.indices, []Expr{r.app()})...))
			ihs = append(ihs, tc.newFVar(r.field.Name+"_ih", ihType, BinderDefault))
		}
		ctorApp := mkApps(NewConst(c.name, indLevels), slices.Concat(params, fvarsToExprs(c.fields))...)
		minorType := mkPi(slices.Concat(c.fields, ihs), mkApps(motive, slices.Concat(c.resultIndices, []Expr{ctorApp})...))
		minorName := c.name[strings.LastIndex(string(c.name), ".")+1:]
		minors = append(minors, tc.newFVar(minorName, minorType, BinderDefault))
	}

	// prefix = params, motive, minors: the arguments shared by every rule.
	prefix := slices.Concat(ic.params, []*FVar{motive}, minors)
	recType := mkPi(slices.Concat(prefix, indices, []*FVar{major}),
		mkApps(motive, slices.Concat(fvarsToExprs(indices), []Expr{major})...))

	recConst := NewConst(recName, paramLevels(recLevelParams))
	var rules []RecursorRule
	for i, c := range ic.ctors {
		var ihVals []Expr
		for _, r := range recFields[i] {
			recArgs := slices.Concat(fvarsToExprs(prefix), r.indices, []Expr{r.app()})
			ihVals = append(ihVals, mkLam(r.xs, mkApps(recConst, recArgs...)))
		}
		rhs := mkLam(slices.Concat(prefix, c.fields), mkApps(minors[i], slices.Concat(fvarsToExprs(c.fields), ihVals)...))
		rules = append(rules, RecursorRule{Ctor: c.name, NumFields: len(c.fields), RHS: rhs})
	}

	k := isZeroLevel(ic.resultLevel) && len(ic.ctors) == 1 && len(ic.ctors[0].fields) == 0
	return &ConstantInfo{Kind: KindRecursor, Name: recName, LevelParams: recLevelParams, Type: recType,
		Rec: &RecursorInfo{Inductive: ind.Name, NumParams: ind.NumParams, NumIndices: ind.NumIndices,
			NumMotives: 1, NumMinors: len(ic.ctors), Rules: rules, K: k}}
}

// checkClaimedRecursor compares the exporter's recursor to the generated one.
func (ic *inductiveChecker) checkClaimedRecursor(rec *ConstantInfo, claimed RecursorDecl) {
	r := rec.Rec
	if !namesEqual(claimed.LevelParams, rec.LevelParams) ||
		claimed.NumParams != r.NumParams || claimed.NumIndices != r.NumIndices ||
		claimed.NumMotives != r.NumMotives || claimed.NumMinors != r.NumMinors ||
		claimed.K != r.K || len(claimed.Rules) != len(r.Rules) {
		fail("recursor %s does not match the generated recursor", rec.Name)
	}
	tc := NewTypeChecker(ic.env, rec.LevelParams)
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
