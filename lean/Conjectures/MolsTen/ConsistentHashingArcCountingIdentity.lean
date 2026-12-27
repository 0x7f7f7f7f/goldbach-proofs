import Mathlib

theorem Conjectures.MolsTen.ConsistentHashingArcCountingIdentity : ∀ (n : ℕ) (a l : Fin n → ℝ) (C ρ : ℝ) (j : Fin n), 0 < n → (∀ i, 0 ≤ a i) → ∑ i, a i = C → (∀ i, a i ≤ a j) → 0 ≤ ρ → (∀ i, l i ≤ ρ * a i) → C ≤ (n : ℝ) * a j ∧ C / (n : ℝ) ≤ a j ∧ ∑ i, l i ≤ ρ * C := by
  intro n a l C ρ j hn ha haC haj hρ hl
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hC : C ≤ (n : ℝ) * a j := by
    calc C = ∑ i, a i := haC.symm
      _ ≤ ∑ _i : Fin n, a j :=
          Finset.sum_le_sum fun i _ => haj i
      _ = (n : ℝ) * a j := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have hload : ∑ i, l i ≤ ρ * C := by
    calc ∑ i, l i ≤ ∑ i, ρ * a i :=
          Finset.sum_le_sum fun i _ => hl i
      _ = ρ * C := by rw [← Finset.mul_sum, haC]
  refine ⟨hC, ?_, hload⟩
  rw [div_le_iff₀ hnR]
  linarith [hC]
