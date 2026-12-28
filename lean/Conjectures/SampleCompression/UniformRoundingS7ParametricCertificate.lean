import Mathlib.Data.Nat.Basic

/- A common arithmetic consequence of ooseven's S7 hypotheses.
   U < b is supplied, not constructed. This statement does not
   bound the misses of a decoder or imply the uniform rounding task. -/
theorem Conjectures.SampleCompression.UniformRoundingS7ParametricCertificate : (∀ (b : ℕ), ∀ (s K n M S U C : ℕ), 0 < K → K < s → n = 2 * s + 1 → U < b → U < M → M ≤ S → C + U = S → 1000 * U < S → U ≤ b - 1 ∧ C = S - U ∧ S < C + b ∧ 1000 * U < S ∧ U < M ∧ K + 1 ≤ s ∧ 2 * K + 3 ≤ n ∧ C ≤ S ∧ 0 < S) := by
  intros
  omega
