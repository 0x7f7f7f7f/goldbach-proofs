import Mathlib

theorem Conjectures.Bsd.ClosureR12ArenaStationV1Reserve : (∀ (n : ℕ), 733 ∣ n ^ 733 - n) := by
  intro n
  haveI : Fact (Nat.Prime 733) := ⟨by norm_num⟩
  apply (Nat.modEq_iff_dvd' (Nat.le_self_pow (by decide : 733 ≠ 0) n)).mp
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ZMod.pow_card]