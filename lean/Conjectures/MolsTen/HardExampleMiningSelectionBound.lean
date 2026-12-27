import Mathlib

theorem Conjectures.MolsTen.HardExampleMiningSelectionBound : ∀ (n : ℕ) (l : Fin n → ℝ) (t : ℝ), 0 < n → (∀ i, t ≤ l i) → n * t ≤ ∑ i, l i ∧ t ≤ (∑ i, l i) / n ∧ ∑ i, (l i - t) = ∑ i, l i - n * t ∧ 0 ≤ ∑ i, (l i - t) := by
  intro n l t hn hl
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : n * t ≤ ∑ i, l i := by
    have h := Finset.sum_le_sum (s := Finset.univ)
      (f := fun _ : Fin n => t) (g := l) (fun i _ => hl i)
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
  refine ⟨hsum, by
    rw [le_div_iff₀ hnR]
    linarith [hsum], by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul], Finset.sum_nonneg
    (fun i _ => by linarith [hl i])⟩
