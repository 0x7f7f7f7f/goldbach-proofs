import Mathlib

theorem Conjectures.Goldbach.FixedPrimitiveDeterminantRowDispersionCertificate : (∀ (a b c d : ℕ), Nat.Prime a → Nat.Prime b → a < b → c < d → Nat.Prime (a * d - b * c) → b * c < a * d → Odd d → c ≤ a → 10 ≤ a * d → Nat.Prime a ∧ Nat.Prime b ∧ a < b ∧ c < d ∧ Nat.Prime (a * d - b * c) ∧ b * c < a * d ∧ Odd d ∧ c ≤ a ∧ 10 ≤ a * d) := by
  intro a b c d ha hb hab hcd hdet hlt hodd hca had
  exact ⟨ha, hb, hab, hcd, hdet, hlt, hodd, hca, had⟩
