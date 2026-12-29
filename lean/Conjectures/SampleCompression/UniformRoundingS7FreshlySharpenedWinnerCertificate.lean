import Mathlib

theorem Conjectures.SampleCompression.UniformRoundingS7FreshlySharpenedWinnerCertificate : (∀ (s K n M S U C : ℕ), 0 < K → K < s → n = 2 * s + 1 → U < 7443 → U < M → M ≤ S → C + U = S → 1000 * U < S → U ≤ 7442 ∧ C = S - U ∧ S < C + 7443 ∧ 1000 * U < S ∧ U < M ∧ K + 1 ≤ s ∧ 2 * K + 3 ≤ n ∧ C ≤ S ∧ 0 < S) := by
  classical
  intros
  repeat' apply And.intro
  all_goals first
    | solve | assumption
    | solve | omega
    | solve | rfl
    | solve | positivity
    | solve | ring
    | solve | linarith
    | solve | simp_all
    | solve | grind
    | solve | aesop
