import Mathlib

theorem Conjectures.Goldbach.Hpd18sRootCorrelationDelta : (∀ (h i : ℕ), (h - 0 = h ∧ Nat.Prime h ∧ 23 * h + 34 * i = 1423303 ∧ h < i ∧ i % 73 = 47 ∧ h + i = 49920) → (23 * h + 34 * i = 1423303 ∧ h + i = 49920 ∧ h - 0 = h) ∧ (h < i ∧ Nat.Prime h ∧ i % 73 = 47)) := by
  intro h i h
  exact ⟨⟨h.2.2.1, h.2.2.2.2.2, h.1⟩, ⟨h.2.2.2.1, h.2.1, h.2.2.2.2.1⟩⟩
