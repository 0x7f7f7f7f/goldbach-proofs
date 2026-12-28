import Mathlib

theorem Conjectures.Goldbach.Hpb18aRotationEnergySuccPredSeam : ∀ (h i : ℕ), Nat.Prime h → i - h = 84 → 17 * h + 28 * i = 1061607 → Nat.Prime i → (7 * h + 23 * i) % 173 = 13 → h > 23489 → (Nat.pred (h + 1) = h) ∧ 17 * h + 28 * i = 1061607 ∧ Nat.Prime i ∧ h > 23489 ∧ i - h = 84 ∧ (7 * h + 23 * i) % 173 = 13 := by
  intro h i h1 h2 h3 h4 h5 h6
  exact ⟨rfl, h3, h4, h6, h2, h5⟩
