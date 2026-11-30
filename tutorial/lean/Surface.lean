-- Surface Lean next to what the kernel receives. Each `-- @example name`
-- starts a block; `gen-surface.sh` runs this file with `lean --json` and
-- collects the messages of each block into ../web/surface.json.
set_option pp.all true

-- @example implicit
-- Implicit arguments and universe levels are filled in by the elaborator.
def twice (f : α → α) (x : α) : α := f (f x)
#print twice
#check twice Nat.succ 3

-- @example numerals
-- Numerals and `+` go through type classes: OfNat and HAdd instances.
def addTwo (n : Nat) : Nat := n + 2
#print addTwo

-- @example eqrec
-- `▸` rewrites with Eq.rec (via Eq.mpr / Eq.symm and friends).
theorem symm' (α : Type) (a b : α) (h : a = b) : b = a := h ▸ Eq.refl a
#print symm'

-- @example rfl
-- `rfl` proofs are checked by definitional unfolding in the kernel.
theorem twoPlusTwo : 2 + 2 = 4 := rfl
#print twoPlusTwo

-- @example decide
-- `by decide` evaluates a Decidable instance: the kernel reduces it to `true`.
theorem decideEx : 10 < 20 := by decide
#print decideEx

-- @example tactic
-- Tactics build an ordinary term; the kernel never sees the tactic script.
theorem andSwap (p q : Prop) (h : p ∧ q) : q ∧ p := by
  constructor
  · exact h.2
  · exact h.1
#print andSwap

-- @example match
-- `match` compiles to an auxiliary `match_1` definition (on Nat literals Lean 4.36 builds it from `dite` and `decEq`; on constructor patterns, from `casesOn`).
def isZero : Nat → Bool
  | 0 => true
  | _ => false
#print isZero
#print isZero.match_1

-- @example structural
-- Structural recursion compiles to brecOn (course-of-values recursion).
def double : Nat → Nat
  | 0 => 0
  | n + 1 => double n + 2
#print double

-- @example proof_aux
-- Proofs inside definitions are abstracted into auxiliary `_proof_` theorems.
def zeroFin (n : Nat) : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
#print zeroFin

-- @example structure
-- A structure is a one-constructor inductive; fields are projection functions.
structure Point where
  x : Nat
  y : Nat
#print Point
#print Point.x
#check @Point.rec

-- @example quot
-- The quotient constants are built into the kernel; Quot.sound is an axiom.
#check @Quot.lift
#check @Quot.sound
#print axioms funext
