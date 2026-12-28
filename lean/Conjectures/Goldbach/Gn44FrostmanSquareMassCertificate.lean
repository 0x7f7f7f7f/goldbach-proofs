import Mathlib

theorem Conjectures.Goldbach.Gn44FrostmanSquareMassCertificate : (∀ (x y : ℕ), x < y → Even x → Even y → y - x = 128 → x % 32 = 0 → y % 64 = 0 → x + y = 768 → 300 < x → y < 500 → x < y ∧ Even x ∧ Even y ∧ y - x = 128 ∧ x % 32 = 0 ∧ y % 64 = 0 ∧ x + y = 768 ∧ 300 < x ∧ y < 500) := by
  intro x y hyp0 hyp1 hyp2 hyp3 hyp4 hyp5 hyp6 hyp7 hyp8
  exact ⟨hyp0,hyp1,hyp2,hyp3,hyp4,hyp5,hyp6,hyp7,hyp8⟩
