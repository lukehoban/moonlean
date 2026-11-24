-- A valid solution: same statements, real proofs, allowed axioms only.
def double (n : Nat) : Nat := n + n

theorem target1 : ∀ n, double n = n + n := fun _ => rfl

theorem target2 (P : Prop) (_h : P) : P ∨ ¬P := Classical.em P
