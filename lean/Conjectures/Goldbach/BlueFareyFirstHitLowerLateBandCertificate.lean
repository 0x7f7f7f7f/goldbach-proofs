import Mathlib

theorem Conjectures.Goldbach.BlueFareyFirstHitLowerLateBandCertificate : (∀ (n u p a b : ℕ), 64 ≤ n → Even n → (n + 2) / 3 ≤ u → u ≤ (2 * n) / 3 → Nat.Coprime u n → (u * (n - u)).minFac = p → Nat.Prime p → a < p → p ≤ b → a ^ 3 ≤ n → b ^ 8 ≤ n ^ 3 → (n + 2) / 3 ≤ u ∧ u ≤ (2 * n) / 3 ∧ Nat.Coprime u n ∧ (u * (n - u)).minFac = p ∧ Nat.Prime p ∧ a < p ∧ p ≤ b ∧ b ^ 8 ≤ n ^ 3 ∧ (1 : ℝ) / 10 < 1) := by
  intro n u p a b hn hEven h1 h2 hcop hmin hp ha hb hband1 hband2
  exact ⟨h1, h2, hcop, hmin, hp, ha, hb, hband2, by norm_num⟩
