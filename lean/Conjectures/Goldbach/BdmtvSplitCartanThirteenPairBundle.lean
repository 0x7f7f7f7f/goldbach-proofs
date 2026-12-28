import Mathlib

theorem Conjectures.Goldbach.BdmtvSplitCartanThirteenPairBundle : (∀ (g k : ℕ), (Nat.Prime k ∧ (g + 2 * k) % 41 = 13 ∧ Nat.Prime g ∧ g % 23 = 8 ∧ k < 13144 ∧ k - g = 100) → (g % 23 = 8 ∧ Nat.Prime g) ∧ (k < 13144 ∧ k - g = 100 ∧ (g + 2 * k) % 41 = 13 ∧ Nat.Prime k)) := by
  intro g k h
  exact ⟨⟨h.2.2.2.1, h.2.2.1⟩, ⟨h.2.2.2.2.1, h.2.2.2.2.2, h.2.1, h.1⟩⟩
