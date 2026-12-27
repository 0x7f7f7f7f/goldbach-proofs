import Mathlib

theorem Conjectures.MolsTen.BanditRegretDecompositionBound : ∀ (n : ℕ) (cnt gap : Fin n → ℝ) (D T : ℝ), (∀ i, 0 ≤ cnt i) → (∀ i, 0 ≤ gap i) → (∀ i, gap i ≤ D) → ∑ i, cnt i = T → ∑ i, cnt i * gap i ≤ D * T ∧ 0 ≤ ∑ i, cnt i * gap i ∧ ∑ i, cnt i * (D - gap i) = D * T - ∑ i, cnt i * gap i ∧ ((∀ i, gap i = D) → ∑ i, cnt i * gap i = D * T) := by
  intro n cnt gap D T hcnt hgap0 hgapD hT
  refine ⟨?_,
    Finset.sum_nonneg (fun i _ => mul_nonneg (hcnt i) (hgap0 i)), ?_, ?_⟩
  · calc ∑ i, cnt i * gap i ≤ ∑ i, cnt i * D :=
          Finset.sum_le_sum (fun i _ =>
            mul_le_mul_of_nonneg_left (hgapD i) (hcnt i))
      _ = D * T := by rw [← Finset.sum_mul, hT, mul_comm]
  · calc ∑ i, cnt i * (D - gap i)
        = ∑ i, (cnt i * D - cnt i * gap i) :=
          Finset.sum_congr rfl (fun i _ => by ring)
      _ = D * T - ∑ i, cnt i * gap i := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hT, mul_comm]
  · intro hgap
    calc ∑ i, cnt i * gap i = ∑ i, cnt i * D :=
          Finset.sum_congr rfl (fun i _ => by rw [hgap i])
      _ = D * T := by rw [← Finset.sum_mul, hT, mul_comm]
