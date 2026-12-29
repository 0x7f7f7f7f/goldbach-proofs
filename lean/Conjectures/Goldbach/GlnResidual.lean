import Mathlib

theorem Conjectures.Goldbach.GlnResidual : (by
  classical
  exact ∀ (N : ℕ) (a b : ℕ → ℝ),
    let r := fun p : ℕ => if (N-p).Prime then (1:ℝ) else 0
    ((∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), a p * r p) - ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), a p * b (N-p))^2 ≤
    (∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), a p ^ 2) * ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), (r p - b (N-p))^2) := by
  intro N a b r
  simpa only [mul_sub, Finset.sum_sub_distrib] using
    Finset.sum_mul_sq_le_sq_mul_sq ((Finset.range (N + 1)).filter Nat.Prime) a
      (fun p => r p - b (N-p))
