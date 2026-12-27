import Mathlib

theorem Conjectures.MolsTen.SpeculativeDecodingAcceptanceProductBound : ∀ (n : ℕ) (a b : Fin n → ℝ), (∀ i, 0 ≤ a i) → (∀ i, a i ≤ 1) → (∀ i, a i ≤ b i) → (∀ i, b i ≤ 1) → 0 ≤ ∏ i, a i ∧ ∏ i, a i ≤ 1 ∧ ∏ i, a i ≤ ∏ i, b i ∧ ∏ i, (a i * b i) = (∏ i, a i) * ∏ i, b i ∧ ∏ i, (a i ^ 2) = (∏ i, a i) ^ 2 ∧ ∏ i, (a i * (1 - a i)) ≤ ∏ i, a i := by
  intro n a b ha0 ha1 hab hb1
  have hprod0 : 0 ≤ ∏ i, a i :=
    Finset.prod_nonneg (fun i _ => ha0 i)
  have hprod1 : ∏ i, a i ≤ 1 := by
    calc ∏ i, a i ≤ ∏ _i : Fin n, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun i _ => ha0 i) (fun i _ => ha1 i)
      _ = 1 := by simp
  refine ⟨hprod0, hprod1, Finset.prod_le_prod₀ (fun i _ => ha0 i)
      (fun i _ => hab i), Finset.prod_mul_distrib, ?_, ?_⟩
  · rw [← Finset.prod_pow]
  · calc ∏ i, (a i * (1 - a i)) = (∏ i, a i) * ∏ i, (1 - a i) :=
          Finset.prod_mul_distrib
      _ ≤ (∏ i, a i) * 1 := by
          apply mul_le_mul_of_nonneg_left _ hprod0
          calc ∏ i, (1 - a i) ≤ ∏ _i : Fin n, (1 : ℝ) :=
                Finset.prod_le_prod₀
                  (fun i _ => by linarith [ha1 i])
                  (fun i _ => by linarith [ha0 i])
            _ = 1 := by simp
      _ = ∏ i, a i := mul_one _
