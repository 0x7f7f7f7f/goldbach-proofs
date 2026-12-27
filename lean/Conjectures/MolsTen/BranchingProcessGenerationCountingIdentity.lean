import Mathlib

theorem Conjectures.MolsTen.BranchingProcessGenerationCountingIdentity : ∀ (n : ℕ) (z : ℕ → ℝ) (μ : ℝ), z 0 = 1 → (∀ k, z (k + 1) = μ * z k) → z n = μ ^ n ∧ ∑ k ∈ Finset.range n, z k = ∑ k ∈ Finset.range n, μ ^ k ∧ (0 ≤ μ → μ ≤ 1 → ∑ k ∈ Finset.range n, z k ≤ (n : ℝ)) := by
  intro n z μ hz0 hstep
  have hpow : ∀ k : ℕ, z k = μ ^ k := by
    intro k
    induction k with
    | zero => rw [hz0]; simp
    | succ k ih => rw [hstep k, ih, pow_succ]; ring
  have hsum : ∑ k ∈ Finset.range n, z k
      = ∑ k ∈ Finset.range n, μ ^ k :=
    Finset.sum_congr rfl fun k _ => hpow k
  refine ⟨hpow n, hsum, fun hμ0 hμ1 => ?_⟩
  rw [hsum]
  calc ∑ k ∈ Finset.range n, μ ^ k
      ≤ ∑ k ∈ Finset.range n, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ =>
          pow_le_one₀ hμ0 hμ1
    _ = (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
