import Mathlib

theorem Conjectures.SampleCompression.UniformRoundingS7RenewedTightenedWinnerCertificate : (∀ (s K n M S U C : ℕ), 0 < K → K < s → n = 2 * s + 1 → U < 7638 → U < M → M ≤ S → C + U = S → 1000 * U < S → U ≤ 7637 ∧ C = S - U ∧ S < C + 7638 ∧ 1000 * U < S ∧ U < M ∧ K + 1 ≤ s ∧ 2 * K + 3 ≤ n ∧ C ≤ S ∧ 0 < S) := by
  intro s K n M S U C hK hKs hn hU hUM hMS hCS h1000
  omega
