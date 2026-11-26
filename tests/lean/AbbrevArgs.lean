-- `S.a` is a projection (an abbreviation). The kernel must not compare the
-- arguments `mk 1000000000` and `mk 3600000000000` field by field, since
-- `fun m => m - k` would then unfold `Nat.sub` k times.
structure S where
  a : Nat
  b : Nat → Nat

def mk (k : Nat) : S := ⟨0, fun m => m - k⟩

theorem abbrevArgsTarget : (mk 1000000000).a = (mk 3600000000000).a := rfl
