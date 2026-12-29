import Mathlib

theorem Conjectures.Goldbach.Gn26CreditLeakageFuchsia : (∀ (s t : ℕ), Nat.Prime s → Nat.Prime t → s * 1 = s → 85 * s + 111 * t = 7435172 → s < t → t % 523 = 341 → (Nat.Prime s ∧ Nat.Prime t ∧ s < t ∧ s * 1 = s) ∧ (85 * s + 111 * t = 7435172 ∧ t % 523 = 341)) := by
  intro s t h1 h2 h3 h4 h5 h6
  exact ⟨⟨h1, h2, h5, h3⟩, ⟨h4, h6⟩⟩
