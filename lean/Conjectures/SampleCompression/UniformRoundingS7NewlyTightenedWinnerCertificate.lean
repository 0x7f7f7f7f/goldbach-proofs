import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.SampleCompression.UniformRoundingS7NewlyTightenedWinnerCertificate : (∀ (s K n M S U C : ℕ), 0 < K → K < s → n = 2 * s + 1 → U < 7410 → U < M → M ≤ S → C + U = S → 1000 * U < S → U ≤ 7409 ∧ C = S - U ∧ S < C + 7410 ∧ 1000 * U < S ∧ U < M ∧ K + 1 ≤ s ∧ 2 * K + 3 ≤ n ∧ C ≤ S ∧ 0 < S) := by
  intros
  first | (norm_num; done) | (linarith; done) | (ring; done) | (omega; done) | (positivity; done) | (field_simp; ring; done) | (field_simp; done) | (simp_all; done)
