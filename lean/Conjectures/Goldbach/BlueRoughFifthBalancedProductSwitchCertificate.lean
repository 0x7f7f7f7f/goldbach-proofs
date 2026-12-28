import Mathlib

theorem Conjectures.Goldbach.BlueRoughFifthBalancedProductSwitchCertificate : (∀ (N u v w : ℕ), Even N → u < v → v < w → N < u ^ 4 → N < (u * v) ^ 2 → Nat.Coprime (u * v) N → N < 3 * (u * v) * w → 3 * (u * v) * w < 2 * N → Even N ∧ u < v ∧ v < w ∧ N < u ^ 4 ∧ N < (u * v) ^ 2 ∧ Nat.Coprime (u * v) N ∧ N < 3 * (u * v) * w ∧ 3 * (u * v) * w < 2 * N ∧ (1 : ℝ) < 6 / 5) := by
  intro N u v w hEven huv hvw h4 hsq hcop hlow hhigh
  exact ⟨hEven, huv, hvw, h4, hsq, hcop, hlow, hhigh, by norm_num⟩
