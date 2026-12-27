import Mathlib

theorem Conjectures.MolsTen.BeamSearchExpansionCountingIdentity : ∀ (B V L : ℕ), 1 ≤ V → ∑ _i ∈ Finset.range L, B * V = L * (B * V) ∧ L * B ≤ L * (B * V) ∧ B ≤ B * V ∧ L * (B * V) = (L * B) * V := by
  intro B V L hV
  refine ⟨by rw [Finset.sum_const, Finset.card_range, smul_eq_mul], ?_, ?_,
    by ring⟩
  · have h : B ≤ B * V := by
      calc B = B * 1 := by ring
        _ ≤ B * V := Nat.mul_le_mul_left B hV
    exact Nat.mul_le_mul_left L h
  · calc B = B * 1 := by ring
      _ ≤ B * V := Nat.mul_le_mul_left B hV
