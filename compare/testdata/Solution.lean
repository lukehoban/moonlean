-- A valid solution: same statements, real proofs, allowed axioms only.
def double (n : Nat) : Nat := n + n

theorem target1 : ∀ n, double n = n + n := fun _ => rfl

theorem target2 (P : Prop) (h : Nonempty P) : P := Classical.choice h
