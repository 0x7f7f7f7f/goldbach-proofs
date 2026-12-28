import Mathlib

theorem Conjectures.Goldbach.Gn35OneBitMediatorCertificate : (∀ (u v w : ℕ), u < v → v < w → v = 3 * u → w = 5 * u → u % 11 = 0 → w - u = 220 → u + v + w = 495 → Odd u → v % 15 = 0 → u < v ∧ v < w ∧ v = 3 * u ∧ w = 5 * u ∧ u % 11 = 0 ∧ w - u = 220 ∧ u + v + w = 495 ∧ Odd u ∧ v % 15 = 0) := by
  intro u v w hyp0 hyp1 hyp2 hyp3 hyp4 hyp5 hyp6 hyp7 hyp8
  exact ⟨hyp0,hyp1,hyp2,hyp3,hyp4,hyp5,hyp6,hyp7,hyp8⟩
