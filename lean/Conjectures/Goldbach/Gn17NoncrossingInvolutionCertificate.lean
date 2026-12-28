import Mathlib

theorem Conjectures.Goldbach.Gn17NoncrossingInvolutionCertificate : (∀ (u v : ℕ), v % 19 = 3 → 24346 = u + v → Nat.Prime v → 12090 < u → Nat.Prime u → v - u = 132 → v < 12270 → u < v → v % 41 = 21 → u % 29 = 14 → (v - u = 132 ∧ v < 12270 ∧ Nat.Prime u ∧ u % 29 = 14) ∧ (v % 19 = 3 ∧ u < v ∧ 12090 < u) ∧ (Nat.Prime v ∧ 24346 = u + v ∧ v % 41 = 21)) := by
  intro u v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨⟨h6, h7, h5, h10⟩, ⟨h1, h8, h4⟩, ⟨h3, h2, h9⟩⟩
