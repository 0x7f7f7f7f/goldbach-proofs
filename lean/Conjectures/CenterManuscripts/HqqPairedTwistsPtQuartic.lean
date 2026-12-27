import Mathlib

theorem Conjectures.CenterManuscripts.HqqPairedTwistsPtQuartic : (let pt := fun (d j : ℕ) => ∃ r y : ℚ, y ≠ 0 ∧ (let x := (j : ℚ) * r ^ 2; y ^ 2 = x ^ 3 - (d : ℚ) ^ 2 * x); ∀ d j : ℕ, pt d j ↔ ∃ r z : ℚ, r ≠ 0 ∧ z ≠ 0 ∧ z ^ 2 = (j : ℚ) ^ 3 * r ^ 4 - (j : ℚ) * (d : ℚ) ^ 2) := by
  show ∀ d j : ℕ, (∃ r y : ℚ, y ≠ 0 ∧ (let x := (j : ℚ) * r ^ 2; y ^ 2 = x ^ 3 - (d : ℚ) ^ 2 * x)) ↔ ∃ r z : ℚ, r ≠ 0 ∧ z ≠ 0 ∧ z ^ 2 = (j : ℚ) ^ 3 * r ^ 4 - (j : ℚ) * (d : ℚ) ^ 2
  intro d j
  constructor
  · rintro ⟨r, y, hy, h⟩
    have h' : y ^ 2 = ((j : ℚ) * r ^ 2) ^ 3 - (d : ℚ) ^ 2 * ((j : ℚ) * r ^ 2) := h
    have hr : r ≠ 0 := by
      intro hr0
      apply hy
      have : y ^ 2 = 0 := by rw [hr0] at h'; simpa using h'
      exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp this
    refine ⟨r, y / r, hr, div_ne_zero hy hr, ?_⟩
    field_simp
    linear_combination h'
  · rintro ⟨r, z, hr, hz, h⟩
    refine ⟨r, r * z, mul_ne_zero hr hz, ?_⟩
    show (r * z) ^ 2 = ((j : ℚ) * r ^ 2) ^ 3 - (d : ℚ) ^ 2 * ((j : ℚ) * r ^ 2)
    linear_combination r ^ 2 * h
