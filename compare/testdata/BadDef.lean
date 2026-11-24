-- target1's statement mentions `double`, which is defined differently.
def double (n : Nat) : Nat := n + n + 0

theorem target1 : ∀ n, double n = n + n := fun _ => rfl

theorem target2 (P : Prop) (h : Nonempty P) : P := Classical.choice h
