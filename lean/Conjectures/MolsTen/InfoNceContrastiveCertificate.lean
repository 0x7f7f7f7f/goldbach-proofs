import Mathlib

theorem Conjectures.MolsTen.InfoNceContrastiveCertificate : ∀ (n : ℕ) (s : Fin n → ℝ) (a τ : ℝ), 0 < τ → 0 < Real.exp (a / τ) / (Real.exp (a / τ) + ∑ i, Real.exp (s i / τ)) ∧ Real.exp (a / τ) / (Real.exp (a / τ) + ∑ i, Real.exp (s i / τ)) ≤ 1 ∧ 0 ≤ -Real.log (Real.exp (a / τ) / (Real.exp (a / τ) + ∑ i, Real.exp (s i / τ))) ∧ 1 - Real.exp (a / τ) / (Real.exp (a / τ) + ∑ i, Real.exp (s i / τ)) = (∑ i, Real.exp (s i / τ)) / (Real.exp (a / τ) + ∑ i, Real.exp (s i / τ)) := by
  intro n s a τ hτ
  set A := Real.exp (a / τ) with hA
  set S := ∑ i, Real.exp (s i / τ) with hS
  have hApos : 0 < A := Real.exp_pos _
  have hSnn : 0 ≤ S :=
    Finset.sum_nonneg fun i _ => (Real.exp_pos _).le
  have hden : 0 < A + S := by linarith
  have hppos : 0 < A / (A + S) := div_pos hApos hden
  have hple : A / (A + S) ≤ 1 := by
    rw [div_le_one hden]
    linarith
  refine ⟨hppos, hple, ?_, by field_simp; ring⟩
  have h := Real.log_nonpos hppos.le hple
  linarith
