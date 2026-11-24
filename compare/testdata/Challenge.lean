-- The challenge: the statements to prove, with placeholder proofs.
def double (n : Nat) : Nat := n + n

theorem target1 : ∀ n, double n = n + n := sorryAx _ false

theorem target2 (P : Prop) (h : Nonempty P) : P := sorryAx _ false
