import Mathlib

theorem Conjectures.Goldbach.Hpd18vForkHarbor : (∀ (v w : ℕ), Nat.pred (v + 1) = v → 47 * v - 27 * w = 514390 → Nat.Prime w → (19 * v + 13 * w) % 67 = 29 → Nat.Prime v → v % 109 = 8 → w - v = 90 → (47 * v - 27 * w = 514390 ∧ Nat.Prime v ∧ (19 * v + 13 * w) % 67 = 29 ∧ w - v = 90 ∧ Nat.pred (v + 1) = v) ∧ (v % 109 = 8 ∧ Nat.Prime w)) := by
  intro v w h1 h2 h3 h4 h5 h6 h7
  exact ⟨⟨h2, h5, h4, h7, h1⟩, ⟨h6, h3⟩⟩
