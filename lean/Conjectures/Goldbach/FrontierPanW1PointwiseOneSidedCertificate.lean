import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.Goldbach.FrontierPanW1PointwiseOneSidedCertificate : (∀ (s t : ℕ), (s % 29 = 24 ∧ t % 13 = 10 ∧ s < t ∧ Nat.Prime s ∧ 10930 < s ∧ s + t = 22004 ∧ Nat.Prime t ∧ t < 11070 ∧ t - s = 90 ∧ t % 41 = 18) → Nat.Prime s ∧ s + t = 22004 ∧ t < 11070 ∧ t - s = 90 ∧ t % 41 = 18 ∧ t % 13 = 10 ∧ Nat.Prime t ∧ s % 29 = 24 ∧ s < t ∧ 10930 < s) := by
  intro v1 v2 h1
  exact ⟨h1.2.2.2.1, ⟨h1.2.2.2.2.2.1, ⟨h1.2.2.2.2.2.2.2.1, ⟨h1.2.2.2.2.2.2.2.2.1, ⟨h1.2.2.2.2.2.2.2.2.2, ⟨h1.2.1, ⟨h1.2.2.2.2.2.2.1, ⟨h1.1, ⟨h1.2.2.1, h1.2.2.2.2.1⟩⟩⟩⟩⟩⟩⟩⟩⟩
