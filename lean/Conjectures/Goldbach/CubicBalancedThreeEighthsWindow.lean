import Mathlib

theorem Conjectures.Goldbach.CubicBalancedThreeEighthsWindow : (by
  classical
  exact ∀ (m : ℤ) (p q : ℕ), (p : ℤ) + (q : ℤ) = m →
    |(p : ℤ) - (q : ℤ)| ^ 3 ≤ m ^ 2 → 64 ≤ m →
    (4 * |(p : ℤ) - (q : ℤ)| ≤ m ∧ 3 * m ≤ 8 * (p : ℤ) ∧ 3 * m ≤ 8 * (q : ℤ))) := by
  intro m p q hsum hbal hm
  set d : ℤ := |(p : ℤ) - (q : ℤ)| with hd
  have hd0 : 0 ≤ d := abs_nonneg _
  have h4 : 4 * d ≤ m := by
    by_contra h
    push_neg at h
    have hcube : m ^ 3 < (4 * d) ^ 3 :=
      pow_lt_pow_left₀ h (by omega) (by norm_num)
    have h64 : (4 * d) ^ 3 = 64 * d ^ 3 := by ring
    have hle : 64 * d ^ 3 ≤ 64 * m ^ 2 := by
      linarith [hbal]
    have hge : 64 * m ^ 2 ≤ m ^ 3 := by
      have hsq : (0 : ℤ) ≤ m ^ 2 := sq_nonneg m
      nlinarith [hm, hsq]
    linarith
  have habs := abs_le.mp (show |(p : ℤ) - (q : ℤ)| ≤ d by rw [hd])
  constructor
  · exact h4
  constructor <;> linarith [habs.1, habs.2, hsum, h4, hd0]
