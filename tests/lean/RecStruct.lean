-- Projections out of recursive structures (lukehoban/moonlean#10): Lean's kernel
-- accepts them, although structure eta does not apply to recursive types.
structure RT where
  name : Nat
  xs : List RT

def RT.leaf (n : Nat) : RT := ⟨n, []⟩

theorem recStructProj : (RT.mk 3 [RT.leaf 1, RT.leaf 2]).xs.length = 2 := by decide

-- Recursive through a dependent field, like Lean.Doc.Part.
structure DT where
  n : Nat
  kids : Fin n → DT

def DT.kidCount (d : DT) : Nat := d.n

theorem recStructDep : DT.kidCount ⟨0, Fin.elim0⟩ = 0 := rfl
