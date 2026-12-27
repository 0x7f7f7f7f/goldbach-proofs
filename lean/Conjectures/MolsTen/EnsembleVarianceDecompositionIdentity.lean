import Mathlib

theorem Conjectures.MolsTen.EnsembleVarianceDecompositionIdentity : ∀ (n : ℕ) (p : Fin n → ℝ) (y m : ℝ), 0 < n → m = (∑ i, p i) / n → ∑ i, (p i - y) ^ 2 = ∑ i, (p i - m) ^ 2 + n * (m - y) ^ 2 ∧ 0 ≤ ∑ i, (p i - m) ^ 2 ∧ n * (m - y) ^ 2 ≤ ∑ i, (p i - y) ^ 2 := by
  intro n p y m hn hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : ∑ i, (p i - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hm,
      mul_div_cancel₀ _ (ne_of_gt hnR)]
    ring
  have hexp : ∀ i : Fin n, (p i - y) ^ 2 =
      (p i - m) ^ 2 + 2 * (m - y) * (p i - m) + (m - y) ^ 2 :=
    fun i => by ring
  have hid : ∑ i, (p i - y) ^ 2 =
      ∑ i, (p i - m) ^ 2 + n * (m - y) ^ 2 := by
    rw [Finset.sum_congr rfl (fun i _ => hexp i),
      Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hnonneg : 0 ≤ ∑ i, (p i - m) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  refine ⟨hid, hnonneg, by rw [hid]; linarith⟩
