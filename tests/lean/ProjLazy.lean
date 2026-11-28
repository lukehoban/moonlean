-- `(slow n s).a =?= (slow' n s).a`, where `slow'` is just `slow`. The kernel
-- must first try `slow n s =?= slow' n s` by lazy unfolding (one step), and
-- not reduce `slow n s` to a constructor up front: that takes n steps.
structure S where
  a : Nat
  b : Nat

def slow : Nat → S → S
  | 0, s => s
  | n + 1, s => slow n ⟨s.b, s.a⟩

def slow' (n : Nat) (s : S) : S := slow n s

theorem projLazyTarget (s : S) :
    (slow 1000000000 s).a = (slow' 1000000000 s).a := rfl
