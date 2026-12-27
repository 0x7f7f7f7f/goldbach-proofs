import Mathlib

theorem Conjectures.MolsTen.HedgeExpertWeightNormalizationBound : (∀ (n m : ℕ) (w : Fin n → ℝ) (l : Fin n → Fin m → ℝ), (∀ i, 0 ≤ w i) → 0 < ∑ i, w i → (∀ i j, 0 ≤ l i j) → (∀ i j, l i j ≤ 1) → ∑ i, w i / (∑ t, w t) = 1 ∧ (∀ j, 0 ≤ ∑ i, (w i / (∑ t, w t)) * l i j) ∧ (∀ j, ∑ i, (w i / (∑ t, w t)) * l i j ≤ 1) ∧ ∑ j, ∑ i, (w i / (∑ t, w t)) * l i j ≤ m ∧ ∑ j, ∑ i, (w i / (∑ t, w t)) * l i j = ∑ i, (w i / (∑ t, w t)) * (∑ j, l i j)) := by
  intro n m w l hw ht hl hu
  have h : (∑ i, w i / (∑ t, w t)) = 1 := by
    rw [← Finset.sum_div, div_self ht.ne']
  have hi (j : Fin m) : ∑ i, w i / (∑ t, w t) * l i j ≤ 1 := by
    refine le_trans ?_ h.le
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right
      (div_nonneg (hw i) ht.le) (hu i j)
  refine ⟨h, fun j => Finset.sum_nonneg fun i _ =>
    mul_nonneg (div_nonneg (hw i) ht.le) (hl i j), hi, ?_, ?_⟩
  · simpa using (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hi j))
  · simp only [Finset.mul_sum]
    exact Finset.sum_comm
