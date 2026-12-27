import Mathlib

theorem Conjectures.MolsTen.AdamBiasCorrectionIdentity : ∀ (β m : ℝ) (t : ℕ), 0 ≤ β → β < 1 → 0 < t → 0 ≤ β ^ t ∧ β ^ t < 1 ∧ (1 - β) * ∑ i ∈ Finset.range t, β ^ i = 1 - β ^ t ∧ 1 ≤ 1 / (1 - β ^ t) ∧ (0 ≤ m → m ≤ m / (1 - β ^ t)) ∧ m / (1 - β ^ t) * (1 - β ^ t) = m := by
  intro β m t hβ0 hβ1 ht
  have hpow0 : 0 ≤ β ^ t := pow_nonneg hβ0 t
  have hpow1 : β ^ t < 1 := pow_lt_one₀ hβ0 hβ1 (ne_of_gt ht)
  have hden : (0 : ℝ) < 1 - β ^ t := by linarith
  have hgeom : (1 - β) * ∑ i ∈ Finset.range t, β ^ i = 1 - β ^ t := by
    have h := mul_geom_sum β t
    linear_combination -h
  refine ⟨hpow0, hpow1, hgeom, ?_, fun hm => ?_, by field_simp⟩
  · rw [le_div_iff₀ hden]
    simp
    linarith
  · rw [le_div_iff₀ hden]
    nlinarith [mul_le_mul_of_nonneg_left (show β ^ t ≤ 1 by linarith) hm]
