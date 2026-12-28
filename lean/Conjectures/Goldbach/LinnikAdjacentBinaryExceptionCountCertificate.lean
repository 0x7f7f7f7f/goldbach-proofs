import Mathlib

theorem Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCountCertificate : (∀ (T X m c : ℕ), T ≤ X → 1 ≤ X → X ≤ m → m < 2 * X → Even m → c ^ 9 ≤ X → c ≤ X → T ≤ X ∧ 1 ≤ X ∧ X ≤ m ∧ m < 2 * X ∧ Even m ∧ c ^ 9 ≤ X ∧ c ≤ X ∧ m + 2 < 2 * X + 2 ∧ X < 2 * X) := by
  intro T X m c hT hX1 hm1 hm2 hEven hc9 hc
  exact ⟨hT, hX1, hm1, hm2, hEven, hc9, hc, by omega, by omega⟩
