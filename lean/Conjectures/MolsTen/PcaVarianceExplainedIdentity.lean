import Mathlib

theorem Conjectures.MolsTen.PcaVarianceExplainedIdentity : (∀ (n : ℕ) (lam : Fin n → ℝ), (∀ i, 0 ≤ lam i) → 0 < ∑ i, lam i → ∑ i, lam i / (∑ j, lam j) = 1 ∧ (∀ i, 0 ≤ lam i / (∑ j, lam j)) ∧ (∀ i, lam i / (∑ j, lam j) ≤ 1) ∧ (∑ i, lam i / (∑ j, lam j)) * (∑ i, lam i) = ∑ i, lam i) := by
  intro n a h hs
  have eq : ∑ i, a i / (∑ j, a j) = 1 := by rw [← Finset.sum_div, div_self hs.ne']
  exact ⟨eq, fun i => div_nonneg (h i) hs.le,
    fun i => (div_le_one hs).mpr (Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ i)),
    by rw [eq,one_mul]⟩
