import Mathlib

theorem Conjectures.SampleCompression.UniformRoundingS7FreshestTightenedWinnerCertificate : (∀ (s K n M S U C : ℕ), 0 < K → K < s → n = 2 * s + 1 → U < 7559 → U < M → M ≤ S → C + U = S → 1000 * U < S → U ≤ 7558 ∧ C = S - U ∧ S < C + 7559 ∧ 1000 * U < S ∧ U < M ∧ K + 1 ≤ s ∧ 2 * K + 3 ≤ n ∧ C ≤ S ∧ 0 < S) := by
  intros
  first | (norm_num; done) | (linarith; done) | (ring; done) | (omega; done) | (positivity; done) | (field_simp; ring; done) | (field_simp; done) | (simp_all; done)
