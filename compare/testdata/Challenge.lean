-- The challenge: the statements to prove, with placeholder proofs.
def double (n : Nat) : Nat := n + n

theorem target1 : ∀ n, double n = n + n := sorry

theorem target2 (P : Prop) (h : P) : P ∨ ¬P := sorry
