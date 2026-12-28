import Mathlib.Data.Nat.Prime.Defs


theorem Conjectures.Goldbach.Gs07WythoffSurvivorDensityIffLatch : (∀ (h i : ℕ), Nat.Prime h → i - h = 92 → 16 * h + 27 * i = 987227 → Nat.Prime i → (11 * h + 19 * i) % 137 = 79 → h % 139 = 105 → (Nat.Prime h ↔ Nat.Prime h) ∧ 16 * h + 27 * i = 987227 ∧ Nat.Prime i ∧ h % 139 = 105 ∧ i - h = 92 ∧ (11 * h + 19 * i) % 137 = 79) := by
  intro u v _ h2 h3 h4 h5 h6
  exact ⟨Iff.rfl,h3,h4,h6,h2,h5⟩
