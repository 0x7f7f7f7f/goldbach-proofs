import Mathlib

theorem Conjectures.MolsTen.BayesianNetworkFactorizationProductBound : ∀ (n : ℕ) (p q : Fin n → ℝ), (∀ i, 0 ≤ p i) → (∀ i, p i ≤ 1) → (∀ i, 0 ≤ q i) → (∀ i, q i ≤ 1) → (∀ i, p i ≤ q i) → 0 ≤ ∏ i, p i ∧ ∏ i, p i ≤ ∏ i, q i ∧ ∏ i, q i ≤ 1 ∧ ∏ i, (p i * q i) = (∏ i, p i) * ∏ i, q i := by
  intro n p q hp0 hp1 hq0 hq1 hpq
  refine ⟨Finset.prod_nonneg (fun i _ => hp0 i),
    Finset.prod_le_prod₀ (fun i _ => hp0 i) (fun i _ => hpq i),
    Finset.prod_le_one₀ (fun i _ => hq0 i) (fun i _ => hq1 i),
    Finset.prod_mul_distrib⟩
