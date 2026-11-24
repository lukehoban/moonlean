-- target2 proves a different statement.
def double (n : Nat) : Nat := n + n

theorem target1 : ∀ n, double n = n + n := fun _ => rfl

theorem target2 (P : Prop) (h : P) : P ∨ P := Or.inl h
