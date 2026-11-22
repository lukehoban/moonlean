mutual
  inductive Even : Nat → Prop
    | zero : Even 0
    | succ : Odd n → Even (n + 1)
  inductive Odd : Nat → Prop
    | succ : Even n → Odd (n + 1)
end

mutual
  inductive Tm where
    | var : Nat → Tm
    | lam : Tm → Tm
    | app : Spine → Tm
  inductive Spine where
    | nil : Spine
    | cons : Tm → Spine → Spine
end

mutual
  def Tm.size : Tm → Nat
    | .var _ => 1
    | .lam t => t.size + 1
    | .app s => s.size + 1
  def Spine.size : Spine → Nat
    | .nil => 0
    | .cons t s => t.size + s.size
end

theorem even4 : Even 4 := .succ (.succ (.succ (.succ .zero)))
theorem mutualSize : (Tm.app (.cons (.var 0) (.cons (.lam (.var 1)) .nil))).size = 4 := rfl

-- Reflexive: a constructor takes a function returning the type itself.
inductive Ord' where
  | zero : Ord'
  | lim : (Nat → Ord') → Ord'

def Ord'.depth : Ord' → Nat → Nat
  | .zero, _ => 0
  | .lim f, n => (f n).depth n + 1

theorem ordDepth : (Ord'.lim fun _ => .lim fun _ => .zero).depth 0 = 2 := rfl
