import Mathlib

theorem Conjectures.Goldbach.Gn27LocalHornGeranium : (∀ (m n : ℕ), (Nat.Prime m ∧ 149 * m - 127 * n = 818570 ∧ (64 * m + 57 * n) % 293 = 279 ∧ m ≠ 0 ∧ m % 541 = 169 ∧ n - m = 144 ∧ Nat.Prime n) → (Nat.Prime m ∧ Nat.Prime n ∧ n - m = 144) ∧ (m ≠ 0 ∧ 149 * m - 127 * n = 818570 ∧ m % 541 = 169 ∧ (64 * m + 57 * n) % 293 = 279)) := by
  intro m n h
  exact ⟨⟨h.1, h.2.2.2.2.2.2, h.2.2.2.2.2.1⟩, ⟨h.2.2.2.1, h.2.1, h.2.2.2.2.1, h.2.2.1⟩⟩
