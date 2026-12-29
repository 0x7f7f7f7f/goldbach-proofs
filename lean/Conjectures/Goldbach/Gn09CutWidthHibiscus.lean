import Mathlib

theorem Conjectures.Goldbach.Gn09CutWidthHibiscus : (∀ (u v : ℕ), (Nat.Prime u ∧ 151 * u - 129 * v = 823738 ∧ (65 * u + 58 * v) % 307 = 291 ∧ 0 + u = u ∧ u % 557 = 411 ∧ v - u = 144 ∧ Nat.Prime v) → (Nat.Prime u ∧ Nat.Prime v ∧ v - u = 144) ∧ (0 + u = u ∧ 151 * u - 129 * v = 823738 ∧ u % 557 = 411 ∧ (65 * u + 58 * v) % 307 = 291)) := by
  intros; aesop
