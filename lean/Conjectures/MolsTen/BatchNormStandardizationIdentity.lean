import Mathlib

theorem Conjectures.MolsTen.BatchNormStandardizationIdentity : ∀ (n : ℕ) (x : Fin n → ℝ) (mu s : ℝ), 0 < n → mu = (∑ i, x i) / n → 0 < s → s ^ 2 = (∑ i, (x i - mu) ^ 2) / n → ∑ i, (x i - mu) = 0 ∧ ∑ i, ((x i - mu) / s) ^ 2 = n ∧ (∑ i, x i) / n = mu ∧ 0 ≤ ∑ i, (x i - mu) ^ 2 := by
  intro n x mu s hn hmu hs hs2
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : ∑ i, (x i - mu) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hmu,
      mul_div_cancel₀ _ (ne_of_gt hnR)]
    ring
  have hnonneg : 0 ≤ ∑ i, (x i - mu) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hpos : 0 < ∑ i, (x i - mu) ^ 2 := by
    have h1 : (0 : ℝ) < s ^ 2 := by positivity
    rw [hs2] at h1
    have h2 : (0 : ℝ) < (∑ i, (x i - mu) ^ 2) / n := h1
    rw [div_pos_iff] at h2
    rcases h2 with ⟨h3, -⟩ | ⟨h3, h4⟩
    · exact h3
    · linarith
  refine ⟨hsum, ?_, hmu.symm, hnonneg⟩
  rw [Finset.sum_congr rfl (fun i _ => div_pow (x i - mu) s 2),
    ← Finset.sum_div, hs2]
  field_simp
