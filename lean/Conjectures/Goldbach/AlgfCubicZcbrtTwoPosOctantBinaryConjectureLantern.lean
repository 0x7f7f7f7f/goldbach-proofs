import Mathlib

theorem Conjectures.Goldbach.AlgfCubicZcbrtTwoPosOctantBinaryConjectureLantern : (∀ (m n : ℕ), n % 103 = 1 → Nat.Prime m → [m, n].length = 2 → n - m = 96 → (17 * m + 10 * n) % 61 = 53 → Nat.Prime n → 41 * m - 24 * n = 426827 → (n - m = 96 ∧ (17 * m + 10 * n) % 61 = 53) ∧ (Nat.Prime m ∧ n % 103 = 1 ∧ Nat.Prime n ∧ [m, n].length = 2 ∧ 41 * m - 24 * n = 426827)) := by
  intro m n h1 h2 h3 h4 h5 h6 h7
  exact ⟨⟨h4, h5⟩, ⟨h2, h1, h6, h3, h7⟩⟩
