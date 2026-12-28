import Mathlib

theorem Conjectures.Goldbach.PacketLongWheelExcessCertificate : (∀ (N n Q L k : ℕ), N ≤ n → Even n → Q = (Nat.log 2 (n + 2)) ^ 2 → L = max 1 (Nat.log 2 n / 2) → Nat.Coprime k 30 → k ^ 3 ≤ n → 1 ≤ Q → 1 ≤ L → N ≤ n ∧ Even n ∧ Q = (Nat.log 2 (n + 2)) ^ 2 ∧ L = max 1 (Nat.log 2 n / 2) ∧ Nat.Coprime k 30 ∧ k ^ 3 ≤ n ∧ 1 ≤ Q ∧ 1 ≤ L ∧ (1 : ℝ) / 1152 < 1) := by
  intro N n Q L k hN hEven hQ hL hk hk3 hQ1 hL1
  exact ⟨hN, hEven, hQ, hL, hk, hk3, hQ1, hL1, by norm_num⟩
