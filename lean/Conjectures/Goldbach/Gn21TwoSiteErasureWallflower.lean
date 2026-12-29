import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.Goldbach.Gn21TwoSiteErasureWallflower : (∀ (m n : ℕ), (Nat.Prime m ∧ 161 * m - 139 * n = 859522 ∧ (70 * m + 63 * n) % 337 = 331 ∧ 2 * m = m + m ∧ m % 607 = 524 ∧ n - m = 144 ∧ Nat.Prime n) → (Nat.Prime m ∧ Nat.Prime n ∧ n - m = 144) ∧ (2 * m = m + m ∧ 161 * m - 139 * n = 859522 ∧ m % 607 = 524 ∧ (70 * m + 63 * n) % 337 = 331)) := by
  intro v1 v2 h1
  exact ⟨⟨h1.1, ⟨h1.2.2.2.2.2.2, h1.2.2.2.2.2.1⟩⟩, ⟨h1.2.2.2.1, ⟨h1.2.1, ⟨h1.2.2.2.2.1, h1.2.2.1⟩⟩⟩⟩
