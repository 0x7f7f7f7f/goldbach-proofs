import Mathlib

theorem Conjectures.MolsTen.MultiplicativeWeightsPotentialIdentity : ∀ (n : ℕ) (w l : Fin n → ℝ) (η : ℝ), 0 < n → 0 ≤ η → (∀ i, 0 < w i) → (∀ i, 0 ≤ l i) → (∀ i, l i ≤ 1) → (∀ i, 0 < w i * Real.exp (-η * l i)) ∧ (∀ i, w i * Real.exp (-η * l i) ≤ w i) ∧ ∑ i, w i * Real.exp (-η * l i) ≤ ∑ i, w i ∧ ∑ i, (w i * Real.exp (-η * l i)) / ∑ j, w j * Real.exp (-η * l j) = 1 := by
  intro n w l η hn hη hw hl0 hl1
  have hexp : ∀ i, Real.exp (-η * l i) ≤ 1 := fun i =>
    Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hη (hl0 i)])
  have hsumpos : 0 < ∑ j, w j * Real.exp (-η * l j) :=
    Finset.sum_pos (fun i _ => mul_pos (hw i) (Real.exp_pos _))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨fun i => mul_pos (hw i) (Real.exp_pos _),
    fun i => by
      have h := mul_le_mul_of_nonneg_left (hexp i) (hw i).le
      simpa using h,
    Finset.sum_le_sum fun i _ => by
      have h := mul_le_mul_of_nonneg_left (hexp i) (hw i).le
      simpa using h, ?_⟩
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt hsumpos)
