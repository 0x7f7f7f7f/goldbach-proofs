import Mathlib

theorem Conjectures.Cuts.Refute7b891066138bed49d14473ef : ¬ (∀ (N p s j : ℕ), Nat.Prime p → N < 3 * p → 3 * p < 2 * N → 1 < N - p → N < (N - p).minFac ^ 5 → Nat.Prime s → 2 ^ j ≤ s → s ≤ 2 ^ (j + 1) - 1 → N < s ^ 6 → s ^ 5 ≤ N → Nat.Prime p ∧ p < N ∧ N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p ∧ N - p < p ∧ N < (N - p).minFac ^ 5 ∧ p ∈ ((Finset.range N).filter (fun p => p.Prime ∧ N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p ∧ N < (N - p).minFac ^ 5)) ∧ 1 ≤ ((Finset.range N).filter (fun p => p.Prime ∧ N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p ∧ N < (N - p).minFac ^ 5)).card ∧ ((Finset.range N).filter (fun p => p.Prime ∧ N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p ∧ N < (N - p).minFac ^ 5)).card ≤ N ∧ Nat.Prime s ∧ 2 ^ j ≤ s ∧ s ≤ 2 ^ (j + 1) - 1 ∧ s ^ 5 ≤ N ∧ N < s ^ 6 ∧ s ∈ ((Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter (fun s => s.Prime ∧ N < s ^ 6 ∧ s ^ 5 ≤ N)) ∧ 1 ≤ ((Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter (fun s => s.Prime ∧ N < s ^ 6 ∧ s ^ 5 ≤ N)).card ∧ ((Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter (fun s => s.Prime ∧ N < s ^ 6 ∧ s ^ 5 ≤ N)).card ≤ 2 ^ j ∧ |(ArithmeticFunction.moebius (N - p) : ℝ)| ≤ 1 ∧ max 0 (-(ArithmeticFunction.moebius (N - p) : ℝ)) ≤ 1 ∧ 0 ≤ max 0 (-(ArithmeticFunction.moebius (N - p) : ℝ))) := by
  intro h
  have hmin : (300 - 127 : ℕ).minFac = 173 := (show Nat.Prime 173 by norm_num).minFac_eq
  have hh := h 300 127 3 1 (by norm_num) (by decide) (by decide) (by decide)
    (by rw [hmin]; norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  exact (by decide : ¬ (300 - 127 : ℕ) < 127) hh.2.2.2.2.2.1
