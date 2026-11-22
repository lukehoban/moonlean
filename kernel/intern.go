package kernel

import "sync"

// internTable implements hash-consing: it maps a node's shallow key (its
// already-interned children plus its own data) to the unique node with that
// key. Tables are global and never shrink, which suits a one-shot checker.
type internTable[K comparable, V any] struct {
	mu sync.Mutex
	m  map[K]V
}

// get returns the node for k, calling mk to create it the first time.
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
