import Mathlib

theorem Conjectures.MolsTen.KaplanMeierSurvivalProductBound : ∀ (n : ℕ) (f : Fin n → ℝ), (∀ i, 0 ≤ f i) → (∀ i, f i ≤ 1) → 0 ≤ ∏ i, f i ∧ ∏ i, f i ≤ 1 ∧ 0 ≤ 1 - ∏ i, f i ∧ ((∀ i, f i = 1) → ∏ i, f i = 1) ∧ ((∃ i, f i = 0) → ∏ i, f i = 0) := by
  intro n f h0 h1
  have hle : ∏ i, f i ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => h0 i) (fun i _ => h1 i)
  refine ⟨Finset.prod_nonneg (fun i _ => h0 i), hle, by linarith,
    fun h => Finset.prod_eq_one (fun i _ => h i), ?_⟩
  rintro ⟨i, hi⟩
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi
