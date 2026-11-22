package kernel

import (
	"errors"
	"fmt"
)

type ConstantKind int

const (
	KindAxiom ConstantKind = iota
	KindDefinition
	KindTheorem
	KindOpaque
	KindInductive
	KindConstructor
	KindRecursor
	KindQuot
)

func (k ConstantKind) String() string {
	return [...]string{"axiom", "def", "theorem", "opaque", "inductive", "constructor", "recursor", "quot"}[k]
}

// ReducibilityHints guide which side of a definitional equality problem is
// unfolded first: the definition with the larger height.
type ReducibilityHints struct {
	Kind   HintsKind
	Height int // for HintsRegular
}

type HintsKind int

const (
	HintsOpaque HintsKind = iota
	HintsRegular
	HintsAbbrev
)

func (h ReducibilityHints) rank() int {
	switch h.Kind {
	case HintsOpaque:
		return 0
	case HintsRegular:
		return 1 + h.Height
	}
	return int(^uint(0) >> 1)
}

// ConstantInfo is a checked constant in the environment.
type ConstantInfo struct {
	Kind        ConstantKind
	Name        Name
	LevelParams []Name
	Type        Expr
	Value       Expr              // definitions, theorems, opaques
	Hints       ReducibilityHints // definitions
	Inductive   *InductiveInfo
	Ctor        *ConstructorInfo
	Rec         *RecursorInfo
	Quot        QuotKind // quotient constants
}

type InductiveInfo struct {
	NumParams, NumIndices int
	All                   []Name // the types of the (mutual) declaration
	Ctors                 []Name
	NumNested             int // auxiliary types used for nested occurrences
	IsRec, IsReflexive    bool
}

type ConstructorInfo struct {
	Inductive                 Name
	Idx, NumParams, NumFields int
}

type RecursorInfo struct {
	Inductive                                    Name // the type of the major premise
	NumParams, NumIndices, NumMotives, NumMinors int
	Rules                                        []RecursorRule
	K                                            bool // supports K-like reduction (e.g. Eq.rec)
}

type RecursorRule struct {
	Ctor      Name
	NumFields int
	RHS       Expr
}

// unfoldable reports whether delta reduction may unfold this constant.
func (c *ConstantInfo) unfoldable() bool {
	return c.Kind == KindDefinition || c.Kind == KindTheorem
}

// ---------------------------------------------------------------------------
// Declarations: the (unchecked) inputs to Environment.Add.

type Declaration interface{ DeclName() Name }

type AxiomDecl struct {
	Name        Name
	LevelParams []Name
	Type        Expr
}

type DefinitionDecl struct {
	Name        Name
	LevelParams []Name
	Type, Value Expr
	Hints       ReducibilityHints
}

type TheoremDecl struct {
	Name        Name
	LevelParams []Name
	Type, Value Expr
}

type OpaqueDecl struct {
	Name        Name
	LevelParams []Name
	Type, Value Expr
}

// InductiveDecl is a (possibly mutual or nested) group of inductive types
// with their constructors, plus the recursors as claimed by the exporter. The
// kernel regenerates the recursors itself and only accepts the declaration if
// the claimed ones match.
type InductiveDecl struct {
	Types []InductiveType
	Ctors []ConstructorDecl
	Recs  []RecursorDecl
}

type InductiveType struct {
	Name                  Name
	LevelParams           []Name
	Type                  Expr
	NumParams, NumIndices int
	Ctors                 []Name
	NumNested             int
	IsRec, IsReflexive    bool
}

type ConstructorDecl struct {
	Name                 Name
	LevelParams          []Name
	Type                 Expr
	Inductive            Name
	Idx                  int
	NumParams, NumFields int
}

type RecursorDecl struct {
	Name                                         Name
	LevelParams                                  []Name
	Type                                         Expr
	NumParams, NumIndices, NumMotives, NumMinors int
	Rules                                        []RecursorRule
	K                                            bool
}

func (d *AxiomDecl) DeclName() Name      { return d.Name }
func (d *DefinitionDecl) DeclName() Name { return d.Name }
func (d *TheoremDecl) DeclName() Name    { return d.Name }
func (d *OpaqueDecl) DeclName() Name     { return d.Name }
func (d *InductiveDecl) DeclName() Name {
	if len(d.Types) == 0 {
		return ""
	}
	return d.Types[0].Name
}

// ---------------------------------------------------------------------------
// Environment

type Environment struct {
	consts     map[Name]*ConstantInfo
	nextFVarID uint64

	// Types and values of constants instantiated at particular universe
	// levels. Const nodes are hash-consed, so the key identifies the levels.
	instCache map[instKey]Expr
}

type instKey struct {
	info  *ConstantInfo
	c     *Const
	value bool // the value rather than the type
}

func NewEnvironment() *Environment {
	return &Environment{consts: map[Name]*ConstantInfo{}, instCache: map[instKey]Expr{}}
}

// instantiate returns the type (or value) of info at c's universe levels.
func (env *Environment) instantiate(info *ConstantInfo, c *Const, value bool) Expr {
	k := instKey{info, c, value}
	if r, ok := env.instCache[k]; ok {
		return r
	}
	e := info.Type
	if value {
		e = info.Value
	}
	r := InstantiateLevelParams(e, info.LevelParams, c.Levels)
	env.instCache[k] = r
	return r
}

func (env *Environment) Get(n Name) (*ConstantInfo, bool) {
	c, ok := env.consts[n]
	return c, ok
}

// KernelError is a type checking failure.
type KernelError struct{ Msg string }

func (e *KernelError) Error() string { return e.Msg }

// fail aborts the current check. Add recovers it and returns it as an error,
// which keeps the checking code free of error plumbing.
func fail(format string, args ...any) {
	panic(&KernelError{fmt.Sprintf(format, args...)})
}

// Add type checks a declaration and, if it is valid, adds it to env.
func (env *Environment) Add(d Declaration) (err error) {
	defer func() {
		if r := recover(); r != nil {
			var ke *KernelError
			if e, ok := r.(error); ok && errors.As(e, &ke) {
				err = fmt.Errorf("%s: %w", d.DeclName(), ke)
				return
			}
			panic(r)
		}
	}()
	switch d := d.(type) {
	case *AxiomDecl:
		env.checkHeader(d.Name, d.LevelParams, d.Type)
		env.consts[d.Name] = &ConstantInfo{Kind: KindAxiom, Name: d.Name, LevelParams: d.LevelParams, Type: d.Type}
	case *DefinitionDecl:
		env.checkHeader(d.Name, d.LevelParams, d.Type)
		env.checkValue(d.LevelParams, d.Type, d.Value)
		env.consts[d.Name] = &ConstantInfo{Kind: KindDefinition, Name: d.Name, LevelParams: d.LevelParams,
			Type: d.Type, Value: d.Value, Hints: d.Hints}
	case *TheoremDecl:
		tc := env.checkHeader(d.Name, d.LevelParams, d.Type)
		if !tc.isProp(d.Type) {
			fail("type of theorem is not a proposition: %s", ExprString(d.Type))
		}
		env.checkValue(d.LevelParams, d.Type, d.Value)
		env.consts[d.Name] = &ConstantInfo{Kind: KindTheorem, Name: d.Name, LevelParams: d.LevelParams,
			Type: d.Type, Value: d.Value, Hints: ReducibilityHints{Kind: HintsOpaque}}
	case *OpaqueDecl:
		env.checkHeader(d.Name, d.LevelParams, d.Type)
		env.checkValue(d.LevelParams, d.Type, d.Value)
		env.consts[d.Name] = &ConstantInfo{Kind: KindOpaque, Name: d.Name, LevelParams: d.LevelParams,
			Type: d.Type, Value: d.Value}
	case *InductiveDecl:
		env.addInductive(d)
	case *QuotDecl:
		env.addQuot(d)
	default:
		fail("unsupported declaration %T", d)
	}
	return nil
}

func (env *Environment) checkFresh(n Name) {
	if _, ok := env.consts[n]; ok {
		fail("%s has already been declared", n)
	}
}

func checkDistinct(lps []Name) {
	seen := map[Name]bool{}
	for _, n := range lps {
		if seen[n] {
			fail("duplicate universe parameter %s", n)
		}
		seen[n] = true
	}
}

// checkHeader checks that the name is new and the type is a well-formed type.
func (env *Environment) checkHeader(n Name, lps []Name, ty Expr) *TypeChecker {
	env.checkFresh(n)
	checkDistinct(lps)
	tc := NewTypeChecker(env, lps)
	tc.ensureSort(tc.Infer(ty))
	return tc
}

// checkValue checks that value has type ty.
func (env *Environment) checkValue(lps []Name, ty, value Expr) {
	tc := NewTypeChecker(env, lps)
	vt := tc.Infer(value)
	if !tc.IsDefEq(vt, ty) {
		fail("value has type\n  %s\nbut is expected to have type\n  %s", ExprString(vt), ExprString(ty))
	}
}
