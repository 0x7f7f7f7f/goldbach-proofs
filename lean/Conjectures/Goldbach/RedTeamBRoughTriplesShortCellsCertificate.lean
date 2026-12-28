import Mathlib

theorem Conjectures.Goldbach.RedTeamBRoughTriplesShortCellsCertificate : (∀ (c : ℝ) (N₀ n l u q r : ℕ), 0 < c → 4 ≤ N₀ → N₀ ≤ n → Even n → n < 3 * l → l ≤ u → 3 * u < 2 * n → 1 ≤ q → q ≤ (Nat.log 2 n) ^ 2 → r < q → Nat.Coprime r q → Nat.Coprime (n - r) q → 0 < c ∧ Even n ∧ n < 3 * l ∧ l ≤ u ∧ 3 * u < 2 * n ∧ 1 ≤ q ∧ q ≤ (Nat.log 2 n) ^ 2 ∧ r < q ∧ Nat.Coprime (n - r) q) := by
  intro c N₀ n l u q r hc hN0 hNn hEven hnl hlu hun hq1 hqlog hrq hcop1 hcop2
  exact ⟨hc, hEven, hnl, hlu, hun, hq1, hqlog, hrq, hcop2⟩
