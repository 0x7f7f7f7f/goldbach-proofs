import Mathlib

theorem Conjectures.MolsTen.DiffusionNoiseScheduleVarianceIdentity : ∀ (n : ℕ) (α : Fin n → ℝ) (s t : ℝ), (∀ i, 0 ≤ α i) → (∀ i, α i ≤ 1) → s ≤ t → 0 ≤ ∏ i, α i ∧ ∏ i, α i ≤ 1 ∧ s ≤ (∏ i, α i) * s + (1 - ∏ i, α i) * t ∧ (∏ i, α i) * s + (1 - ∏ i, α i) * t ≤ t := by
  intro n α s t hα0 hα1 hst
  have hprod0 : 0 ≤ ∏ i, α i :=
    Finset.prod_nonneg fun i _ => hα0 i
  have hprod1 : ∏ i, α i ≤ 1 := by
    have hgen : ∀ s : Finset (Fin n), ∏ i ∈ s, α i ≤ 1 := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        exact mul_le_one₀ (hα1 a)
          (Finset.prod_nonneg fun i _ => hα0 i) ih
    exact hgen Finset.univ
  set A := ∏ i, α i with hA
  have hdiff : (A * s + (1 - A) * t) - s = (1 - A) * (t - s) := by ring
  have hdiff2 : t - (A * s + (1 - A) * t) = A * (t - s) := by ring
  refine ⟨hprod0, hprod1, ?_, ?_⟩
  · have h := mul_nonneg (show (0 : ℝ) ≤ 1 - A by linarith)
      (show (0 : ℝ) ≤ t - s by linarith)
    linarith [hdiff, h]
  · have h := mul_nonneg hprod0 (show (0 : ℝ) ≤ t - s by linarith)
    linarith [hdiff2, h]
