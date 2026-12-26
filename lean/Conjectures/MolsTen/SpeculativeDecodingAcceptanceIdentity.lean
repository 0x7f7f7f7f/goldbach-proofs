import Mathlib

theorem Conjectures.MolsTen.SpeculativeDecodingAcceptanceIdentity : ∀ (n : ℕ) (p q : Fin n → ℝ), (∀ i, 0 < q i) → ∑ i, q i * min 1 (p i / q i) = ∑ i, min (q i) (p i) ∧ ∀ i, min (q i) (p i) ≤ q i := by
  intro n p q hq
  refine ⟨Finset.sum_congr rfl fun i _ => ?_,
    fun i => min_le_left _ _⟩
  by_cases h : p i ≤ q i
  · have hdiv : p i / q i ≤ 1 :=
      (div_le_iff₀ (hq i)).mpr (by simpa using h)
    rw [min_eq_right hdiv, min_eq_right h]
    exact mul_div_cancel₀ _ (ne_of_gt (hq i))
  · push_neg at h
    have hdiv : (1 : ℝ) ≤ p i / q i :=
      (le_div_iff₀ (hq i)).mpr (by simpa using le_of_lt h)
    rw [min_eq_left hdiv, min_eq_left (le_of_lt h), mul_one]
