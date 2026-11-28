-- A projection whose value is a partial application of Quot.lift, applied to
-- Quot.mk (lukehoban/moonlean#28; Mathlib's FreeGroup.prod_mk, PerfectClosure.mk_inv).
def r : Nat → Nat → Prop := fun _ _ => False

structure H where
  f : Quot r → Nat

def h0 : H := ⟨Quot.lift (fun x => x + 1) (fun _ _ h => False.elim h)⟩

theorem quotProj (a : Nat) : h0.f (Quot.mk r a) = a + 1 := rfl
