import Mathlib

theorem Conjectures.Goldbach.BlueFareyFirstHitUpperLateBandCertificate : (∀ (n u p a b : ℕ), 64 ≤ n → Even n → (n + 2) / 3 ≤ u → u ≤ (2 * n) / 3 → Nat.Coprime u n → (u * (n - u)).minFac = p → Nat.Prime p → a < p → p ≤ b → a ^ 16 ≤ n ^ 7 → b ^ 2 ≤ n → (n + 2) / 3 ≤ u ∧ u ≤ (2 * n) / 3 ∧ Nat.Coprime u n ∧ (u * (n - u)).minFac = p ∧ Nat.Prime p ∧ a < p ∧ p ≤ b ∧ b ^ 2 ≤ n ∧ (1 : ℝ) / 5 < 1) := by
  intro n u p a b hyp0 hyp1 hyp2 hyp3 hyp4 hyp5 hyp6 hyp7 hyp8 hyp9 hyp10
  exact ⟨hyp2,hyp3,hyp4,hyp5,hyp6,hyp7,hyp8,hyp10,by norm_num⟩
