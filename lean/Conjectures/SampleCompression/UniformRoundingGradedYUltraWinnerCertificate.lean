import Mathlib

theorem Conjectures.SampleCompression.UniformRoundingGradedYUltraWinnerCertificate : (∀ (s K n M S U C : ℕ), 0 < K → K < s → n = 2 * s + 1 → U < 23166 → U < M → M ≤ S → C + U = S → 500 * U < S → U ≤ 23165 ∧ C = S - U ∧ S < C + 23166 ∧ 500 * U < S ∧ U < M ∧ K + 1 ≤ s ∧ 2 * K + 2 ≤ n ∧ C ≤ S ∧ 0 < S) := by
  intro s K n M S U C hK hs hn hU hUM hMS hCS hshare
  omega
