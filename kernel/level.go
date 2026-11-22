package kernel

import (
	"fmt"
	"sync"
)

// Level is a universe level: 0 | succ l | max l1 l2 | imax l1 l2 | u
//
// Levels are hash-consed: the constructors below return the same pointer for
// structurally equal levels, so syntactic equality is pointer equality.
type Level interface{ id() uint32 }

type levelNode struct{ uid uint32 } // unique id, used in Const intern keys

func (n *levelNode) id() uint32 { return n.uid }

type LevelZero struct{ levelNode }
type LevelSucc struct {
	levelNode
	Of Level
}
type LevelMax struct {
	levelNode
	L, R Level
}
type LevelIMax struct {
	levelNode
	L, R Level
}
type LevelParam struct {
	levelNode
	Name Name
}

type levelKind uint8

const (
	levelZero levelKind = iota
	levelSucc
	levelMax
	levelIMax
	levelParam
)

type levelKey struct {
	kind levelKind
	l, r Level
	name Name
}

var levelTable = struct {
	sync.Mutex
	m map[levelKey]Level
}{m: map[levelKey]Level{}}

func internLevel(k levelKey) Level {
	levelTable.Lock()
	defer levelTable.Unlock()
	if l, ok := levelTable.m[k]; ok {
		return l
	}
	n := levelNode{uint32(len(levelTable.m) + 1)}
	var l Level
	switch k.kind {
	case levelZero:
		l = &LevelZero{n}
	case levelSucc:
		l = &LevelSucc{n, k.l}
	case levelMax:
		l = &LevelMax{n, k.l, k.r}
	case levelIMax:
		l = &LevelIMax{n, k.l, k.r}
	case levelParam:
		l = &LevelParam{n, k.name}
	}
	levelTable.m[k] = l
	return l
}

var Zero = internLevel(levelKey{kind: levelZero})

func Succ(l Level) Level    { return internLevel(levelKey{kind: levelSucc, l: l}) }
func Max(l, r Level) Level  { return internLevel(levelKey{kind: levelMax, l: l, r: r}) }
func IMax(l, r Level) Level { return internLevel(levelKey{kind: levelIMax, l: l, r: r}) }
func Param(n Name) Level    { return internLevel(levelKey{kind: levelParam, name: n}) }

func isZeroLevel(l Level) bool { return l == Zero }

func levelHasParam(l Level) bool {
	switch l := l.(type) {
	case *LevelSucc:
		return levelHasParam(l.Of)
	case *LevelMax:
		return levelHasParam(l.L) || levelHasParam(l.R)
	case *LevelIMax:
		return levelHasParam(l.L) || levelHasParam(l.R)
	case *LevelParam:
		return true
	}
	return false
}

func LevelString(l Level) string {
	switch l := l.(type) {
	case *LevelZero:
		return "0"
	case *LevelSucc:
		n := 1
		inner := l.Of
		for s, ok := inner.(*LevelSucc); ok; s, ok = inner.(*LevelSucc) {
			n++
			inner = s.Of
		}
		if isZeroLevel(inner) {
			return fmt.Sprint(n)
		}
		return fmt.Sprintf("%s+%d", LevelString(inner), n)
	case *LevelMax:
		return fmt.Sprintf("(max %s %s)", LevelString(l.L), LevelString(l.R))
	case *LevelIMax:
		return fmt.Sprintf("(imax %s %s)", LevelString(l.L), LevelString(l.R))
	case *LevelParam:
		return string(l.Name)
	}
	panic("unreachable")
}

// levelParamsOf returns the universe parameters mentioned in l.
func levelParamsOf(l Level) []Name {
	switch l := l.(type) {
	case *LevelSucc:
		return levelParamsOf(l.Of)
	case *LevelMax:
		return append(levelParamsOf(l.L), levelParamsOf(l.R)...)
	case *LevelIMax:
		return append(levelParamsOf(l.L), levelParamsOf(l.R)...)
	case *LevelParam:
		return []Name{l.Name}
	}
	return nil
}

func levelsEqual(as, bs []Level) bool {
	if len(as) != len(bs) {
		return false
	}
	for i := range as {
		if !LevelEquiv(as[i], bs[i]) {
			return false
		}
	}
	return true
}

// InstantiateLevel substitutes levels for the parameters names.
func InstantiateLevel(l Level, names []Name, levels []Level) Level {
	switch l := l.(type) {
	case *LevelSucc:
		return Succ(InstantiateLevel(l.Of, names, levels))
	case *LevelMax:
		return Max(InstantiateLevel(l.L, names, levels), InstantiateLevel(l.R, names, levels))
	case *LevelIMax:
		return IMax(InstantiateLevel(l.L, names, levels), InstantiateLevel(l.R, names, levels))
	case *LevelParam:
		for i, n := range names {
			if n == l.Name {
				return levels[i]
			}
		}
	}
	return l
}

// isNotZero is a syntactic check that l is never 0.
func isNotZero(l Level) bool {
	switch l := l.(type) {
	case *LevelSucc:
		return true
	case *LevelMax:
		return isNotZero(l.L) || isNotZero(l.R)
	case *LevelIMax:
		return isNotZero(l.R)
	}
	return false
}

// simplify removes trivial max/imax nodes.
func simplify(l Level) Level {
	switch l := l.(type) {
	case *LevelSucc:
		return Succ(simplify(l.Of))
	case *LevelMax:
		a, b := simplify(l.L), simplify(l.R)
		if isZeroLevel(a) {
			return b
		}
		if isZeroLevel(b) {
			return a
		}
		return Max(a, b)
	case *LevelIMax:
		a, b := simplify(l.L), simplify(l.R)
		switch {
		case isZeroLevel(b):
			return Zero
		case isNotZero(b):
			return simplify(Max(a, b))
		case isZeroLevel(a):
			return b
		}
		return IMax(a, b)
	}
	return l
}

func substParam(l Level, p Name, v Level) Level {
	return InstantiateLevel(l, []Name{p}, []Level{v})
}

// zeroDeciders returns the parameters that decide whether l is zero.
func zeroDeciders(l Level) []Name {
	switch l := l.(type) {
	case *LevelParam:
		return []Name{l.Name}
	case *LevelMax:
		return append(zeroDeciders(l.L), zeroDeciders(l.R)...)
	case *LevelIMax:
		return zeroDeciders(l.R)
	}
	return nil
}

func findIMax(l Level) *LevelIMax {
	switch l := l.(type) {
	case *LevelSucc:
		return findIMax(l.Of)
	case *LevelMax:
		if r := findIMax(l.L); r != nil {
			return r
		}
		return findIMax(l.R)
	case *LevelIMax:
		return l
	}
	return nil
}

// levelTerm is `param + offset` (or just `offset` when param is empty).
type levelTerm struct {
	param  Name
	offset int
}

func flatten(l Level, k int, out []levelTerm) []levelTerm {
	switch l := l.(type) {
	case *LevelZero:
		return append(out, levelTerm{"", k})
	case *LevelSucc:
		return flatten(l.Of, k+1, out)
	case *LevelMax:
		return flatten(l.R, k, flatten(l.L, k, out))
	case *LevelParam:
		return append(out, levelTerm{l.Name, k})
	}
	panic("flatten: unexpected imax")
}

// LevelLeq decides whether a <= b for every assignment of the parameters.
//
// imax is eliminated by case-splitting a parameter p into p = 0 and
// p = succ p. What remains is a max of `param + k` terms, which is easy to
// compare.
func LevelLeq(a, b Level) bool {
	a, b = simplify(a), simplify(b)
	im := findIMax(a)
	if im == nil {
		im = findIMax(b)
	}
	if im != nil {
		p := zeroDeciders(im.R)[0]
		succP := Succ(Param(p))
		return LevelLeq(substParam(a, p, Zero), substParam(b, p, Zero)) &&
			LevelLeq(substParam(a, p, succP), substParam(b, p, succP))
	}
	bs := flatten(b, 0, nil)
	for _, x := range flatten(a, 0, nil) {
		ok := false
		for _, y := range bs {
			if x.param == "" && x.offset <= y.offset {
				ok = true // y is at least y.offset
			} else if x.param != "" && x.param == y.param && x.offset <= y.offset {
				ok = true
			}
		}
		if !ok {
			return false
		}
	}
	return true
}

// LevelEquiv decides whether a and b are equal under every assignment.
func LevelEquiv(a, b Level) bool {
	return a == b || (LevelLeq(a, b) && LevelLeq(b, a))
}
