import Mathlib

theorem Conjectures.Goldbach.Gs10InteriorLaneWidthCertificate : (∀ (u v : ℕ), v % 41 = 13 → Nat.Prime v → 8980 > v → v - u = 84 → Nat.Prime u → u > 8840 → u + v = 17818 → v > u → u % 29 = 22 → v - u = 84 ∧ 8980 > v ∧ Nat.Prime v ∧ v % 41 = 13 ∧ u + v = 17818 ∧ Nat.Prime u ∧ u > 8840 ∧ v > u ∧ u % 29 = 22) := by
  intro u v h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h3, h2, h1, h0, h6, h4, h5, h7, h8⟩
