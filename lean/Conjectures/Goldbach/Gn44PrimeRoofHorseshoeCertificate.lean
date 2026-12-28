import Mathlib

theorem Conjectures.Goldbach.Gn44PrimeRoofHorseshoeCertificate : (∀ (u v w : ℕ), u < v → v < w → v - u = 42 → w - v = 84 → u + v + w = 420 → Even u → v % 18 = 0 → w % 30 = 0 → 80 < u → u < v ∧ v < w ∧ v - u = 42 ∧ w - v = 84 ∧ u + v + w = 420 ∧ Even u ∧ v % 18 = 0 ∧ w % 30 = 0 ∧ 80 < u) := by
  intros
  simp_all only [and_self]
