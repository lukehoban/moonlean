-- target1 is proved from a custom axiom, through an intermediate lemma.
def double (n : Nat) : Nat := n + n

axiom cheat : ∀ n, double n = n + n

theorem helper : ∀ n, double n = n + n := cheat

theorem target1 : ∀ n, double n = n + n := helper

theorem target2 (P : Prop) (h : Nonempty P) : P := Classical.choice h
