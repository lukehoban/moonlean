universe u

-- 1. Variables, lambda, Pi
theorem test01 (P : Prop) : P → P :=
  fun h => h

-- 2. Nested binders and de Bruijn indices
theorem test02 (P Q : Prop) : P → Q → P :=
  fun hp _ => hp

-- 3. Multiple function applications
theorem test03 (P Q R : Prop) :
    (P → Q → R) → (P → Q) → P → R :=
  fun f g p => f p (g p)

-- 4. Modus ponens
theorem test04 (P Q : Prop) :
    P → (P → Q) → Q :=
  fun hp f => f hp

-- 5. Higher-order function arguments
theorem test05 (P Q R : Prop) :
    (P → Q → R) → Q → P → R :=
  fun f q p => f p q

-- 6. Universe polymorphism (a `def`: `(α : Sort u) → α → α` is not a Prop)
def test06 (α : Sort u) : α → α :=
  fun x => x

-- 7. Let binding and zeta reduction
theorem test07 (P : Prop) : P → P :=
  fun h =>
    let x : P := h
    x

-- 8. Equality constructor
theorem test08 (α : Type) (x : α) : x = x :=
  Eq.refl x

-- 9. Dependent equality elimination
theorem test09 (α : Type) (a b : α) :
    a = b → b = a :=
  fun h => h ▸ Eq.refl a

-- 10. Recursive computation
theorem test10 (n : Nat) : n + 0 = n :=
  Eq.refl n
