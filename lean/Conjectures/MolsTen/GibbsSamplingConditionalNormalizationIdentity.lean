import Mathlib

theorem Conjectures.MolsTen.GibbsSamplingConditionalNormalizationIdentity : (∀ (n m : ℕ) (w : Fin n → Fin m → ℝ) (s : Fin n → ℝ), (∀ i j, 0 ≤ w i j) → (∀ i, ∑ j, w i j = s i) → (∀ i, 0 < s i) → (∀ i, ∑ j, w i j / s i = 1) ∧ ∑ i, ∑ j, w i j / s i = n ∧ (∀ i j, w i j / s i ≤ 1) ∧ ∑ j, ∑ i, w i j / s i = n ∧ (∀ i, ∑ j, (1 - w i j / s i) = m - 1)) := by
  intro n m w s hw hs hp
  have row : ∀ i, ∑ j, w i j / s i = 1 := by
    intro i
    rw [← Finset.sum_div, hs i, div_self (hp i).ne']
  have total : ∑ i, ∑ j, w i j / s i = (n : ℝ) := by simp [row]
  refine ⟨row, total, ?_, by rw [Finset.sum_comm]; exact total, ?_⟩
  · intro i j
    apply (div_le_one (hp i)).mpr
    rw [← hs i]
    exact Finset.single_le_sum (f := w i) (fun t _ => hw i t) (Finset.mem_univ j)
  · intro i
    rw [Finset.sum_sub_distrib, row i]
    simp
