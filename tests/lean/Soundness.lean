import Lean
open Lean

/-! Declarations for the soundness audit against the Lean v4.33.1-era kernel fixes (issue #18).
Most are ordinary; those marked "skips the kernel" are added with `debug.skipKernelTC`, so the
export contains them although Lean's kernel rejects them, and MoonLean must reject them too. The
inductive types Lean rejects can't be added that way; export_test.mbt builds them. -/

set_option maxRecDepth 10000

/-! ## Non-transitive definitional equality (lean4#14806, lean4#14807)
`a ≡ b` (proof irrelevance on the `Acc` argument) and `b ≡ c` (`Acc.rec` reduces on `Acc.intro`),
but `a ≢ c`: `a` is stuck on the opaque `seed`. -/
namespace NonTrans

def step (x : Bool) (n : Nat) (ih : (m : Nat) → m < n → Bool) : Bool :=
  match n with
  | 0 => x
  | k + 1 => ih k (Nat.lt_succ_self k)

def run (x : Bool) (n : Nat) (h : Acc (· < ·) n) : Bool :=
  Acc.rec (fun m _ => step x m) h

opaque seed : Acc (· < ·) 1 := Nat.lt_wfRel.wf.apply 1
def a := run false 1 seed
def b := run false 1 (Acc.intro 1 fun _ => Acc.inv seed)
def c := run false 0 (Acc.inv seed (Nat.lt_succ_self 0))
def fa (x : Bool) := run x 1 seed
def fb (x : Bool) := run x 1 (Acc.intro 1 fun _ => Acc.inv seed)
def fc (x : Bool) := run x 0 (Acc.inv seed (Nat.lt_succ_self 0))

theorem run_eq (x : Bool) (n : Nat) (h : Acc (· < ·) n) : run x n h = x := by
  induction h with
  | intro n smaller ih =>
    cases n with
    | zero => rfl
    | succ n => simpa only [run, step] using ih n (Nat.lt_succ_self n)

-- a = c holds propositionally, though not definitionally.
theorem ac : a = c := (run_eq false _ _).trans (run_eq false _ _).symm

def P : Prop := a = b
def Q : Prop := a = c
opaque witness : Q := ac

def gate (h : P) : Type := Eq.rec (motive := fun _ _ => Type) Prop h

theorem observedProofsFalse (T : Prop) (observe : T → Bool) (p q : T)
    (onFalse : observe p = false) (onTrue : observe q = true) : False := by
  have same : p = q := proof_irrel p q
  exact Bool.noConfusion (onFalse.symm.trans ((congrArg observe same).trans onTrue))

end NonTrans

/-! ## lean4#14807: `is_prop` must require a sort
`Owner h : gate h`, which is `Prop` when `h` is a variable (Eq.rec is K-like and `a ≡ b`). Applied
to `witness : Q`, which is accepted as a `P` (`c ≡ b`), `gate witness` is stuck since `a ≢ c`.
Projecting a `Bool` out of a `proposition` proof then proves `False`. -/
/-- Adds a definition; with `skip`, without kernel checking. -/
def defn (name : Name) (type value : Expr) (skip := false) : CoreM Unit :=
  withOptions (debug.skipKernelTC.set · skip) <| addDecl <| .defnDecl
    { name := name, levelParams := [], type := type, value := value, hints := .abbrev,
      safety := .safe }

def ind (nparams : Nat) (name : Name) (type ctor : Expr) : CoreM Unit :=
  addDecl <| .inductDecl [] nparams
    [{ name := name, type := type, ctors := [{ name := name ++ `mk, type := ctor }] }] false

open NonTrans in
run_meta do
  let owner := `IsProp.Owner
  let p := mkConst ``P
  let bool := mkConst ``Bool
  ind 1 owner (mkForall `h .default p (mkApp (mkConst ``gate) (.bvar 0)))
    (mkForall `h .default p (mkForall `bit .default bool (mkApp (mkConst owner) (.bvar 1))))
  defn `IsProp.asProp (mkForall `h .default p (mkSort 0))
    (mkLambda `h .default p (mkApp (mkConst owner) (.bvar 0)))
  defn `IsProp.proposition (mkSort 0) (mkApp (mkConst `IsProp.asProp) (mkConst ``witness))
  let prop := mkConst `IsProp.proposition
  -- skips the kernel: Lean rejects it with "type expected"
  defn `IsProp.observe (mkForall `proof .default prop bool)
    (mkLambda `proof .default prop (mkProj owner 0 (.bvar 0))) (skip := true)
  let ctor := mkApp (mkConst (owner ++ `mk)) (mkConst ``witness)
  defn `IsProp.falseProof prop (mkApp ctor (mkConst ``false))
  defn `IsProp.trueProof prop (mkApp ctor (mkConst ``true))
  let refl (bit : Expr) := mkApp2 (mkConst ``Eq.refl [1]) bool bit
  let boom := mkAppN (mkConst ``observedProofsFalse)
    #[prop, mkConst `IsProp.observe, mkConst `IsProp.falseProof, mkConst `IsProp.trueProof,
      refl (mkConst ``false), refl (mkConst ``true)]
  withOptions (debug.skipKernelTC.set · true) <| addDecl <| .thmDecl
    { name := `IsProp.boom, levelParams := [], type := mkConst ``False, value := boom }

/-! ## lean4#14806: `is_def_eq` must not depend on earlier queries
`Gate x i j k l` has the single constructor `Gate.mk x : Gate x (fc x) (fb x) (fa x) (fc x)`;
export_test.mbt builds an `Owner` whose constructor field reduces only if `fa ≡ fc`. -/
run_meta do
  let bool := mkConst ``Bool
  let x := mkBVar 0
  let v (n : Name) := mkApp (mkConst n) x
  let gate := `DefEq.Gate
  let ty := (List.range 5).foldr (fun _ body => mkForall `bit .default bool body) (mkSort 0)
  let res := mkAppN (mkConst gate)
    #[x, v ``NonTrans.fc, v ``NonTrans.fb, v ``NonTrans.fa, v ``NonTrans.fc]
  ind 1 gate ty (mkForall `x .default bool res)

/-! ## lean4#14576 and lean4#14582: projections and uniform occurrences -/
namespace Proj

inductive W : Type where | mk (p : Bool)
structure C where b : Bool
inductive L (α : Type) : Type where | mk
inductive L2 (α : Type) (β : Type) : Type where | mk (a : α)
inductive L' (α : Type) (b : Bool) : Type where | mk
def Ignore (_ : Type) : Type := Unit
def IdT (α : Type 1) : Type 1 := α

def rightProj : Bool := (C.mk true).1

end Proj

open Proj in
run_meta do
  -- skips the kernel: projects field 0 of C out of a W
  defn `Proj.wrongProj (mkConst ``Bool)
    (mkProj ``C 0 (mkApp (mkConst ``W.mk) (mkConst ``true))) (skip := true)
  -- Accepted by Lean v4.33.1+: H has no parameters, so the occurrence in an index is fine.
  let HNat := mkApp (mkConst `Proj.H) (mkConst ``Nat)
  ind 0 `Proj.H (mkForall `i .default (mkSort 1) (mkSort 1))
    (mkForall `l .default (mkApp (mkConst ``L) (mkApp (mkConst `Proj.H) HNat)) HNat)
  -- Accepted: the constructor's parameter binder `IdT Type` is defeq to `Type`.
  ind 1 `Proj.V (mkForall `p .default (mkSort 1) (mkSort 1))
    (mkForall `p .default (mkApp (mkConst ``IdT) (mkSort 1))
      (mkForall `l .default (mkApp (mkConst ``L) (mkApp (mkConst `Proj.V) (mkBVar 0)))
        (mkApp (mkConst `Proj.V) (mkBVar 1))))

namespace Proj
-- Parameter types only have to agree up to defeq (lean4 tests/elab/inductiveDefeqParams.lean).
mutual
inductive Id1 (a : Type) : Type where
  | mk : Id2 a → Id1 a
inductive Id2 (a : id Type) : Type where
  | mk : Id1 a → Id2 a
end

inductive K (a : id Type) : Type where
  | mk : K a → K a

inductive T (p : Type) where
  | mk : Ignore (T (id p)) → List (T p) → T p
end Proj
