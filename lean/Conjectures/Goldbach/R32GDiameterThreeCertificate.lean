import Mathlib

theorem Conjectures.Goldbach.R32GDiameterThreeCertificate : (∀ (n u v w : ℕ), 10 ≤ n → u ≤ n → v ≤ n → w ≤ n → u ≠ v → Nat.Prime (u + w) → Nat.Prime (w + v) → Odd u → Odd v → 10 ≤ n ∧ u ≤ n ∧ v ≤ n ∧ w ≤ n ∧ u ≠ v ∧ Nat.Prime (u + w) ∧ Nat.Prime (w + v) ∧ Odd u ∧ Odd v) := by
  intro n u v w h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
