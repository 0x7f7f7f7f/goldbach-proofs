import Mathlib

theorem Conjectures.MolsTen.DartsSoftmaxNormalizationBound : (∀ (n : ℕ) (a : Fin n → ℝ), 0 < n → ∑ i, Real.exp (a i) / (∑ j, Real.exp (a j)) = 1 ∧ (∀ i, 0 < Real.exp (a i) / (∑ j, Real.exp (a j))) ∧ ∀ i, Real.exp (a i) / (∑ j, Real.exp (a j)) ≤ 1) := by
  intro n a hn
  have bound (i : Fin n) : Real.exp (a i) ≤ ∑ j, Real.exp (a j) :=
    Finset.single_le_sum (f := fun j => Real.exp (a j)) (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)
  have h := lt_of_lt_of_le (Real.exp_pos _) (bound ⟨0, hn⟩)
  refine ⟨?_, fun i => div_pos (Real.exp_pos _) h, fun i => (div_le_one h).2 (bound i)⟩
  rw [← Finset.sum_div, div_self h.ne']
