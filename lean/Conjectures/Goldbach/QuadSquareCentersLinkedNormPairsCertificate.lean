import Mathlib

theorem Conjectures.Goldbach.QuadSquareCentersLinkedNormPairsCertificate : (∀ (m d : ℕ), 4 ≤ m → 1 ≤ d → d ≤ m → d ^ 4 ≤ m ^ 3 → d ^ 2 < 2 * m ^ 2 → Nat.Prime (2 * m ^ 2 - d ^ 2) → Nat.Prime (2 * m ^ 2 + d ^ 2) → d < m → Odd d → 4 ≤ m ∧ 1 ≤ d ∧ d ≤ m ∧ d ^ 4 ≤ m ^ 3 ∧ d ^ 2 < 2 * m ^ 2 ∧ Nat.Prime (2 * m ^ 2 - d ^ 2) ∧ Nat.Prime (2 * m ^ 2 + d ^ 2) ∧ d < m ∧ Odd d) := by
  intro m d hm hd hdm hpow hsq hminus hplus hlt hodd
  exact ⟨hm, hd, hdm, hpow, hsq, hminus, hplus, hlt, hodd⟩
