-- `h0.f` is a projection that reduces to the partial application `Quot.lift id _`,
-- which is then applied to `Quot.mk r a`. The kernel must keep reducing after the
-- head of an application reduces to another application (#28).
def r : Nat → Nat → Prop := fun _ _ => False
structure H where f : Quot r → Nat
def h0 : H := ⟨Quot.lift (fun x => x) (fun _ _ h => False.elim h)⟩
theorem quotProjTarget (a : Nat) : h0.f (Quot.mk r a) = a := rfl
