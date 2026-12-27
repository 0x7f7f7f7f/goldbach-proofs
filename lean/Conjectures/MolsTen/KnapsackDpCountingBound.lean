import Mathlib.Data.Nat.Basic

theorem Conjectures.MolsTen.KnapsackDpCountingBound : (∀ (n W cells : ℕ), cells = (n + 1) * (W + 1) → cells = n * W + n + W + 1 ∧ n ≤ cells ∧ W ≤ cells ∧ n * W ≤ cells) := by
  intros
  first | omega | grind
