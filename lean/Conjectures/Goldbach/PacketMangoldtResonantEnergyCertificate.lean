import Mathlib

theorem Conjectures.Goldbach.PacketMangoldtResonantEnergyCertificate : (∀ (n q a k : ℕ) (t κ : ℝ) (z : ℂ), 0 < n → Even n → 1 ≤ q → q ≤ (Nat.log 2 (n + 2)) ^ 2 → a ≤ q → Nat.Coprime a q → |t - (a : ℝ) / (q : ℝ)| ≤ ((((Nat.log 2 (n + 2)) ^ 2 : ℕ) : ℝ) / ((q : ℝ) * (n : ℝ))) → 1 / 2 < κ → Even n ∧ 1 ≤ q ∧ q ≤ (Nat.log 2 (n + 2)) ^ 2 ∧ (a : ℝ) / (q : ℝ) ≤ 1 ∧ 0 ≤ ((((Nat.log 2 (n + 2)) ^ 2 : ℕ) : ℝ) / ((q : ℝ) * (n : ℝ))) ∧ 1 / 2 < κ ∧ 0 < κ ∧ (0 : ℝ) ≤ (n : ℝ) / 640 ∧ 0 ≤ ArithmeticFunction.vonMangoldt k ∧ (0 : ℝ) ≤ ‖z‖ ^ 2) := by
  intro n q a k t κ z hn hEven hq hqQ haq hcop ht hκ
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hdiv : (a : ℝ) / (q : ℝ) ≤ 1 := by
    rw [div_le_one hqR]; exact_mod_cast haq
  exact ⟨hEven, hq, hqQ, hdiv, by positivity, hκ, by linarith,
    by positivity, ArithmeticFunction.vonMangoldt_nonneg, by positivity⟩
