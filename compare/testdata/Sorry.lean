-- target1 is proved with sorry (the sorryAx axiom).
def double (n : Nat) : Nat := n + n

theorem target1 : ∀ n, double n = n + n := sorry

theorem target2 (P : Prop) (_h : P) : P ∨ ¬P := Classical.em P
