import Mathlib

theorem Conjectures.Goldbach.SmoothMixedCuspSavingCuspLedger : (∀ (b e : ℕ), ((3 * b + e) % 47 = 7 ∧ Nat.Prime e ∧ e < 14364 ∧ Nat.Prime b ∧ 2 * b + 3 * e = 71323 ∧ b % 53 = 3 ∧ e - b = 96) → (e - b = 96 ∧ e < 14364 ∧ Nat.Prime b) ∧ (b % 53 = 3 ∧ Nat.Prime e ∧ (3 * b + e) % 47 = 7 ∧ 2 * b + 3 * e = 71323)) := by
  intro b e h
  exact ⟨⟨h.2.2.2.2.2.2, h.2.2.1, h.2.2.2.1⟩, ⟨h.2.2.2.2.2.1, h.2.1, h.1, h.2.2.2.2.1⟩⟩
