import Mathlib.Data.Nat.Prime.Defs


theorem Conjectures.Goldbach.Hpd18aSignedMixingPairSeal : (∀ (j k : ℕ), j > 22989 → Nat.Prime j → (23 * j + 3 * k) % 149 = 12 → 29 * j - 14 * k = 344297 → Nat.Prime k → k - j = 92 → k % 151 = 28 → ((j, k) = (j, k)) ∧ 29 * j - 14 * k = 344297 ∧ Nat.Prime k ∧ j > 22989 ∧ (23 * j + 3 * k) % 149 = 12 ∧ k - j = 92 ∧ k % 151 = 28) := by
  intro u v h1 h2 h3 h4 h5 h6 h7
  exact ⟨rfl,h4,h5,h1,h3,h6,h7⟩
