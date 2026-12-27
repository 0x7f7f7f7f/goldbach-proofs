import Mathlib

theorem Conjectures.Goldbach.BeaumontWindowBounds :
    ∀ n p q : ℕ, 3 * p ≤ 2 * n → 2 * n ≤ 6 * p →
      |(p : ℤ) + (q : ℤ) - (n : ℤ)| ≤ 2 →
      (n : ℝ) / 3 ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * (n : ℝ) / 3 ∧
      |(q : ℤ) - ((n : ℤ) - (p : ℤ))| ≤ 2 ∧
      (n : ℝ) / 3 - 2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 * (n : ℝ) / 3 + 2 := by
  intro n p q h1 h2 h3
  have h1R : 3 * (p : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h1
  have h2R : 2 * (n : ℝ) ≤ 6 * (p : ℝ) := by exact_mod_cast h2
  have h3' : |(q : ℤ) - ((n : ℤ) - (p : ℤ))| ≤ 2 := by
    have e : (q : ℤ) - ((n : ℤ) - (p : ℤ)) = (p : ℤ) + (q : ℤ) - (n : ℤ) := by ring
    rw [e]; exact h3
  have hqR : |(q : ℝ) - ((n : ℝ) - (p : ℝ))| ≤ 2 := by
    rw [abs_le] at h3' ⊢
    constructor
    · have h := h3'.1
      have h' : (-2 : ℝ) ≤ (q : ℝ) - ((n : ℝ) - (p : ℝ)) := by exact_mod_cast h
      linarith
    · have h := h3'.2
      have h' : (q : ℝ) - ((n : ℝ) - (p : ℝ)) ≤ (2 : ℝ) := by exact_mod_cast h
      linarith
  refine ⟨by linarith, by linarith, h3', ?_, ?_⟩ <;> linarith [abs_le.mp hqR]
