import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.Goldbach.AnchorThreeSplitSplitBundle : (∀ (m n : ℕ), (8 * m + 3 * n) % 61 = 19 → Nat.Prime m → 7 * n - m = 100234 → m + n = 33294 → m % 37 = 27 → m < n → (7 * n - m = 100234 ∧ m + n = 33294 ∧ Nat.Prime m ∧ m % 37 = 27) ∧ (m < n ∧ (8 * m + 3 * n) % 61 = 19)) := by
  intro v1 v2 h1 h2 h3 h4 h5 h6
  exact ⟨⟨h3, ⟨h4, ⟨h2, h5⟩⟩⟩, ⟨h6, h1⟩⟩
