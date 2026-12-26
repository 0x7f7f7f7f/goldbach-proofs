import Mathlib

theorem Conjectures.MolsTen.MixtureOfExpertsLoadBalancingCertificate : ∀ (n : ℕ) (f : Fin n → ℝ), 0 < n → (∀ i, 0 ≤ f i) → ∑ i, f i = 1 → (1 : ℝ) / n ≤ ∑ i, f i ^ 2 ∧ 1 ≤ (n : ℝ) * ∑ i, f i ^ 2 ∧ ∑ i, (f i - 1 / (n : ℝ)) ^ 2 = ∑ i, f i ^ 2 - 1 / (n : ℝ) := by
  intro n f hn hf hf1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnn : (n : ℝ) ≠ 0 := ne_of_gt hnR
  have hexpand : ∑ i, (f i - 1 / (n : ℝ)) ^ 2
      = ∑ i, f i ^ 2 - 1 / (n : ℝ) := by
    have hpoint : ∀ i : Fin n, (f i - 1 / (n : ℝ)) ^ 2
        = f i ^ 2 - 2 / (n : ℝ) * f i + (1 / (n : ℝ)) ^ 2 :=
      fun i => by ring
    rw [Finset.sum_congr rfl (fun i _ => hpoint i),
      Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hf1, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp <;> ring
  have hvar : 0 ≤ ∑ i, (f i - 1 / (n : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hlower : (1 : ℝ) / n ≤ ∑ i, f i ^ 2 := by
    linarith [hvar, hexpand]
  refine ⟨hlower, ?_, hexpand⟩
  have hmul := mul_le_mul_of_nonneg_left hlower (le_of_lt hnR)
  rw [mul_one_div_cancel hnn] at hmul
  exact hmul
