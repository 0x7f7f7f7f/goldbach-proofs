import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.SampleCompression.UniformRoundingGradedXTightenedWinnerCertificate : (∀ (s K n M S U C : ℕ), 0 < K → K < s → n = 2 * s → U < 9361 → U < M → M ≤ S → C + U = S → 500 * U < S → U ≤ 9360 ∧ C = S - U ∧ S < C + 9361 ∧ 500 * U < S ∧ U < M ∧ K + 1 ≤ s ∧ 2 * K + 2 ≤ n ∧ C ≤ S ∧ 0 < S) := by
  intros
  first | (norm_num; done) | (linarith; done) | (ring; done) | (omega; done) | (positivity; done) | (field_simp; ring; done) | (field_simp; done) | (simp_all; done)
