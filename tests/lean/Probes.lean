-- Features the RH proof (Lean v4.33.1) relies on; see issue #18.

-- Mutual reflexive inductive, the shape of the proof's PrincipalizationCertificate
-- (con-leche and con-ron as bundled with Lean v4.36.0 reject it).
mutual
inductive PCert : Nat → Type where
  | leaf : (n : Nat) → PCert n
  | node : (n : Nat) → (h : ∀ m, m < n → PCert m) → OCert n → PCert n
inductive OCert : Nat → Type where
  | mk : (n : Nat) → PCert n → OCert n
end

def PCert.depth : PCert n → Nat
  | .leaf _ => 0
  | .node _ _ (.mk _ p) => p.depth + 1

theorem pcertDepth : (PCert.node 1 (fun m _ => .leaf m) (.mk 1 (.leaf 1))).depth = 1 := rfl

partial def loopy (n : Nat) : Nat := if n = 0 then 0 else loopy (n / 2) + 1

theorem eagerT : eagerReduce (2 ^ 64 % 7) = 2 := rfl
theorem bigPow : 2 ^ 70000 % 3 = 1 := by decide +kernel
theorem bvAdd : (0xFFFF#16 + 1#16) = 0#16 := by decide
theorem bvMul : (12345678#64 * 87654321#64) = 1082152022374638#64 := by decide
theorem charToNat : 'a'.toNat = 97 := rfl
theorem intDiv : ((3600000000000 : Int) / 3600) = 1000000000 := by decide
theorem intDivNeg : ((-7 : Int) / 2) = -4 := by decide
