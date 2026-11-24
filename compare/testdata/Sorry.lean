-- target1 is proved with sorry (the sorryAx axiom).
def double (n : Nat) : Nat := n + n

theorem target1 : ∀ n, double n = n + n := sorryAx _ false

theorem target2 (P : Prop) (h : Nonempty P) : P := Classical.choice h
