-- funext is proved via Quot.sound, so checking this needs quotient support.
theorem funextTarget : (fun n : Nat => n + 0) = id := funext Nat.add_zero
