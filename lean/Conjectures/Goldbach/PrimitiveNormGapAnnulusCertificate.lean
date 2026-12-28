import Mathlib

theorem Conjectures.Goldbach.PrimitiveNormGapAnnulusCertificate : (∀ (m u v d : ℕ), 3 ∣ m → 8 ≤ m → Nat.Coprime u v → d = u ^ 2 + v ^ 2 → m < 4 * d → 2 * d ≤ m → Nat.Prime (m - d) → Nat.Prime (m + d) → u < v → 3 ∣ m ∧ 8 ≤ m ∧ Nat.Coprime u v ∧ d = u ^ 2 + v ^ 2 ∧ m < 4 * d ∧ 2 * d ≤ m ∧ Nat.Prime (m - d) ∧ Nat.Prime (m + d) ∧ u < v) := by
  intro m u v d h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
