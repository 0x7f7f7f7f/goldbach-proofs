import Mathlib

theorem Conjectures.Goldbach.Hpb18vLoadCertificate : (∀ (a b : ℕ), (20512 = a + b ∧ Nat.Prime a ∧ 10190 < a ∧ b > a ∧ b % 41 = 10 ∧ Nat.Prime b ∧ a % 29 = 3 ∧ b - a = 90) → (b % 41 = 10 ∧ b > a ∧ Nat.Prime a) ∧ (a % 29 = 3 ∧ b - a = 90) ∧ (10190 < a ∧ Nat.Prime b ∧ 20512 = a + b)) := by
  intro a b h
  exact ⟨⟨h.2.2.2.2.1, h.2.2.2.1, h.2.1⟩, ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩, ⟨h.2.2.1, h.2.2.2.2.2.1, h.1⟩⟩
