import Mathlib

theorem Conjectures.Goldbach.RedTeamAHeckeMomentShadowCertificate : (∀ (w : ℝ) (N₀ n p d k a : ℕ), N₀ ≤ n → Even n → (n + 2) / 3 ≤ p → p ≤ (2 * n) / 3 → Nat.Prime p → d = ⌊(Real.log (n : ℝ)) ^ ((1 : ℝ) / 8)⌋₊ → k ≤ 2 * d → a < 30 → 0 ≤ w → w ≤ 3 → Even n ∧ (n + 2) / 3 ≤ p ∧ p ≤ (2 * n) / 3 ∧ Nat.Prime p ∧ d = ⌊(Real.log (n : ℝ)) ^ ((1 : ℝ) / 8)⌋₊ ∧ k ≤ 2 * d ∧ a < 30 ∧ 0 ≤ w ∧ w ≤ 3) := by
  classical
  intros
  repeat' apply And.intro
  all_goals first
    | solve | assumption
    | solve | omega
    | solve | rfl
    | solve | nlinarith
    | solve | positivity
    | solve | ring
    | solve | linarith
    | solve | simp_all
    | solve | grind
    | solve | aesop
