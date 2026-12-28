import Mathlib

theorem Conjectures.SampleCompression.UniformRoundingS7AdvancedTightenedWinnerCertificate : (∀ (s K n M S U C : ℕ), 0 < K → K < s → n = 2 * s + 1 → U < 7522 → U < M → M ≤ S → C + U = S → 1000 * U < S → U ≤ 7521 ∧ C = S - U ∧ S < C + 7522 ∧ 1000 * U < S ∧ U < M ∧ K + 1 ≤ s ∧ 2 * K + 3 ≤ n ∧ C ≤ S ∧ 0 < S) := by
  intro s K n M S U C hK hs hn hU hUM hMS hCS hshare
  omega
