import Mathlib

theorem Conjectures.MolsTen.KeplerIterationContractionCertificate : ∀ (x : ℕ → ℝ) (M e xs : ℝ), 0 ≤ e → e < 1 → xs = M + e * xs → (∀ i, x (i + 1) = M + e * x i) → ∀ k, x k - xs = e ^ k * (x 0 - xs) ∧ |x k - xs| = e ^ k * |x 0 - xs| ∧ |x (k + 1) - xs| ≤ |x k - xs| := by
  intro x M e xs he0 he1 hxs hstep k
  have hdiff : ∀ k, x k - xs = e ^ k * (x 0 - xs) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [hstep k, pow_succ]
        have : M + e * x k - xs = e * (x k - xs) := by
          linear_combination -hxs
        rw [this, ih]
        ring
  have habs : ∀ k, |x k - xs| = e ^ k * |x 0 - xs| := by
    intro k
    rw [hdiff k, abs_mul, abs_pow, abs_of_nonneg he0]
  refine ⟨hdiff k, habs k, ?_⟩
  rw [habs (k + 1), habs k, pow_succ]
  have hnn : (0 : ℝ) ≤ e ^ k * |x 0 - xs| :=
    mul_nonneg (pow_nonneg he0 k) (abs_nonneg _)
  nlinarith [(mul_nonneg (sub_nonneg.mpr (le_of_lt he1)) hnn)]
