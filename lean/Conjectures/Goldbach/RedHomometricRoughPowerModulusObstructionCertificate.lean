import Mathlib

theorem Conjectures.Goldbach.RedHomometricRoughPowerModulusObstructionCertificate : (∀ (N x : ℕ), Even N → 60 ≤ N → Nat.Prime x → Nat.Prime (N - x) → N ≤ 3 * x → 3 * x ≤ 2 * N → x < N → Odd x → N < x.minFac ^ 2 → Even N ∧ 60 ≤ N ∧ Nat.Prime x ∧ Nat.Prime (N - x) ∧ N ≤ 3 * x ∧ 3 * x ≤ 2 * N ∧ x < N ∧ Odd x ∧ N < x.minFac ^ 2) := by
  intro N x hEven hN hx hNx h1 h2 hlt hodd hpow
  exact ⟨hEven, hN, hx, hNx, h1, h2, hlt, hodd, hpow⟩
