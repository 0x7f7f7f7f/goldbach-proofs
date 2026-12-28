import Mathlib

theorem Conjectures.Goldbach.AnchorThreeSplitCertificate : (∀ (p q r : ℕ), Prime p → Odd p → 7 ≤ p → Prime q → Prime r → 3 < q → 3 < r → q + r = p + 3 → q < p → r < p → Prime p ∧ 7 ≤ p ∧ Prime q ∧ Prime r ∧ 3 < q ∧ 3 < r ∧ q + r = p + 3 ∧ q < p ∧ r < p) := by
  intro p q r hyp0 hyp1 hyp2 hyp3 hyp4 hyp5 hyp6 hyp7 hyp8 hyp9
  exact ⟨hyp0,hyp2,hyp3,hyp4,hyp5,hyp6,hyp7,hyp8,hyp9⟩
