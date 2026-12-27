import Mathlib

theorem Conjectures.MolsTen.MultiHeadAttentionParameterCountingBound : ∀ (h d dh : ℕ), 0 < h → 0 < dh → h * dh = d → 4 * (h * (d * dh)) = 4 * (d * d) ∧ dh ≤ d ∧ h * dh ≤ d ∧ d ≤ 4 * (d * d) := by
  intro h d dh hh hdh hd
  have hdpos : 0 < d := by rw [← hd]; positivity
  refine ⟨by
    have e : 4 * (h * (d * dh)) = 4 * ((h * dh) * d) := by ring
    rw [e, hd], by
    calc dh = 1 * dh := by ring
      _ ≤ h * dh := Nat.mul_le_mul_right dh hh
      _ = d := hd, le_of_eq hd, by
    calc d = 1 * d := by ring
      _ ≤ (4 * d) * d := Nat.mul_le_mul_right d (by omega)
      _ = 4 * (d * d) := by ring⟩
