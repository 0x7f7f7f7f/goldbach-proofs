import Mathlib

theorem Conjectures.Goldbach.AlgfGringAnchorFiveSplitConjectureCertificate : (∀ (x y : ℕ), (x % 17 = 10 ∧ x + y = 15184 ∧ Nat.Prime y ∧ 7520 < x ∧ x < y ∧ y < 7670 ∧ x % 29 = 1 ∧ Nat.Prime x ∧ y - x = 102 ∧ y % 41 = 17) → (x < y ∧ y % 41 = 17 ∧ x % 17 = 10) ∧ (Nat.Prime x ∧ x + y = 15184 ∧ y < 7670) ∧ (Nat.Prime y ∧ x % 29 = 1 ∧ y - x = 102 ∧ 7520 < x)) := by
  intro x y h
  exact ⟨⟨h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2, h.1⟩, ⟨h.2.2.2.2.2.2.2.1, h.2.1, h.2.2.2.2.2.1⟩, ⟨h.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.1⟩⟩
