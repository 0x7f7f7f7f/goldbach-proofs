import Mathlib

theorem Conjectures.SampleCompression.UniformRoundingGradedYTightenedWinnerCertificate : (∀ (s K n M S U C : ℕ), 0 < K → K < s → n = 2 * s + 1 → U < 23387 → U < M → M ≤ S → C + U = S → 500 * U < S → U ≤ 23386 ∧ C = S - U ∧ S < C + 23387 ∧ 500 * U < S ∧ U < M ∧ K + 1 ≤ s ∧ 2 * K + 2 ≤ n ∧ C ≤ S ∧ 0 < S) := by
  omega
