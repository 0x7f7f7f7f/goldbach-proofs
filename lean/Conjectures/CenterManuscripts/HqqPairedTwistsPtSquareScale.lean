import Mathlib

theorem Conjectures.CenterManuscripts.HqqPairedTwistsPtSquareScale : (let pt := fun (d j : ℕ) => ∃ r y : ℚ, y ≠ 0 ∧ (let x := (j : ℚ) * r ^ 2; y ^ 2 = x ^ 3 - (d : ℚ) ^ 2 * x); ∀ d j t : ℕ, t ≠ 0 → (pt (t ^ 2 * d) j ↔ pt d j)) := by
  show ∀ d j t : ℕ, t ≠ 0 → ((∃ r y : ℚ, y ≠ 0 ∧ (let x := (j : ℚ) * r ^ 2; y ^ 2 = x ^ 3 - ((t ^ 2 * d : ℕ) : ℚ) ^ 2 * x)) ↔ ∃ r y : ℚ, y ≠ 0 ∧ (let x := (j : ℚ) * r ^ 2; y ^ 2 = x ^ 3 - (d : ℚ) ^ 2 * x))
  intro d j t ht
  have htq : (t : ℚ) ≠ 0 := by exact_mod_cast ht
  constructor
  · rintro ⟨r, y, hy, h⟩
    refine ⟨r / t, y / t ^ 3, div_ne_zero hy (pow_ne_zero 3 htq), ?_⟩
    show (y / (t : ℚ) ^ 3) ^ 2 = ((j : ℚ) * (r / t) ^ 2) ^ 3 - (d : ℚ) ^ 2 * ((j : ℚ) * (r / t) ^ 2)
    have h' : y ^ 2 = ((j : ℚ) * r ^ 2) ^ 3 - ((t ^ 2 * d : ℕ) : ℚ) ^ 2 * ((j : ℚ) * r ^ 2) := h
    push_cast at h'
    field_simp
    linear_combination h'
  · rintro ⟨r, y, hy, h⟩
    refine ⟨t * r, (t : ℚ) ^ 3 * y, mul_ne_zero (pow_ne_zero 3 htq) hy, ?_⟩
    show ((t : ℚ) ^ 3 * y) ^ 2 = ((j : ℚ) * ((t : ℚ) * r) ^ 2) ^ 3 - ((t ^ 2 * d : ℕ) : ℚ) ^ 2 * ((j : ℚ) * ((t : ℚ) * r) ^ 2)
    have h' : y ^ 2 = ((j : ℚ) * r ^ 2) ^ 3 - (d : ℚ) ^ 2 * ((j : ℚ) * r ^ 2) := h
    push_cast
    linear_combination (t : ℚ) ^ 6 * h'
