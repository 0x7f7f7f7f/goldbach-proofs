import Mathlib

theorem Conjectures.Goldbach.BalancedChenRealWindow :
    ∀ n p q : ℕ, p + q = n → (p - q) ^ 2 ≤ n → (q - p) ^ 2 ≤ n →
      |(p : ℝ) - (n : ℝ) / 2| ≤ Real.sqrt (n : ℝ) / 2 ∧
      |(q : ℝ) - (n : ℝ) / 2| ≤ Real.sqrt (n : ℝ) / 2 ∧
      ((n : ℝ) - Real.sqrt (n : ℝ)) / 2 ≤ (p : ℝ) ∧
      (p : ℝ) ≤ ((n : ℝ) + Real.sqrt (n : ℝ)) / 2 ∧
      ((n : ℝ) - Real.sqrt (n : ℝ)) / 2 ≤ (q : ℝ) ∧
      (q : ℝ) ≤ ((n : ℝ) + Real.sqrt (n : ℝ)) / 2 := by
  intro n p q hsum h1 h2
  have key : ((p : ℝ) - (q : ℝ)) ^ 2 ≤ (n : ℝ) := by
    rcases le_total p q with h | h
    · have e : ((p : ℝ) - (q : ℝ)) ^ 2 = (((q - p) ^ 2 : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_sub h]
        ring
      rw [e]
      exact_mod_cast h2
    · have e : ((p : ℝ) - (q : ℝ)) ^ 2 = (((p - q) ^ 2 : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_sub h]
      rw [e]
      exact_mod_cast h1
  have hsumR : (n : ℝ) = (p : ℝ) + (q : ℝ) := by exact_mod_cast hsum.symm
  have hp2 : (2 * (p : ℝ) - (n : ℝ)) ^ 2 ≤ (n : ℝ) := by
    have e : 2 * (p : ℝ) - (n : ℝ) = (p : ℝ) - (q : ℝ) := by
      rw [hsumR]
      ring
    rw [e]
    exact key
  have hq2 : (2 * (q : ℝ) - (n : ℝ)) ^ 2 ≤ (n : ℝ) := by
    have e : 2 * (q : ℝ) - (n : ℝ) = -((p : ℝ) - (q : ℝ)) := by
      rw [hsumR]
      ring
    rw [e, neg_sq]
    exact key
  have hs : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg n)
  have habsp : |2 * (p : ℝ) - (n : ℝ)| ≤ Real.sqrt (n : ℝ) :=
    abs_le_of_sq_le_sq (by rw [hs]; exact hp2) (Real.sqrt_nonneg _)
  have habsq : |2 * (q : ℝ) - (n : ℝ)| ≤ Real.sqrt (n : ℝ) :=
    abs_le_of_sq_le_sq (by rw [hs]; exact hq2) (Real.sqrt_nonneg _)
  obtain ⟨hp1, hp2'⟩ := abs_le.mp habsp
  obtain ⟨hq1, hq2'⟩ := abs_le.mp habsq
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩,
    by linarith, by linarith, by linarith, by linarith⟩
