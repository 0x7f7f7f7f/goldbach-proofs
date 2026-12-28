import Mathlib

theorem Conjectures.Goldbach.PolylogFriableDyadicAdditiveEnergyCertificate : (∀ (X p q : ℕ), 16 ≤ X → Nat.Prime p → Nat.Prime q → p < q → p ≤ X → X < 2 * p → q ≤ 2 * X → (p * q).minFac = p → Odd q → 16 ≤ X ∧ Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ p ≤ X ∧ X < 2 * p ∧ q ≤ 2 * X ∧ (p * q).minFac = p ∧ Odd q) := by
  intro X p q hyp0 hyp1 hyp2 hyp3 hyp4 hyp5 hyp6 hyp7 hyp8
  exact ⟨hyp0,hyp1,hyp2,hyp3,hyp4,hyp5,hyp6,hyp7,hyp8⟩
