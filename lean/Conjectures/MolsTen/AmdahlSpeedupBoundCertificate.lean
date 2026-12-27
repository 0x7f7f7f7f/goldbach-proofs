import Mathlib

theorem Conjectures.MolsTen.AmdahlSpeedupBoundCertificate : ∀ (p : ℝ) (n : ℕ), 0 ≤ p → p < 1 → 1 ≤ n → 1 ≤ 1 / ((1 - p) + p / n) ∧ 1 / ((1 - p) + p / n) ≤ 1 / (1 - p) ∧ 1 / ((1 - p) + p / n) ≤ n ∧ 0 < (1 - p) + p / n := by
  intro p n hp0 hp1 hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hpn : p / n ≤ p := by
    rw [div_le_iff₀ hn0]
    nlinarith [hp0, hnR]
  have hden : (0 : ℝ) < (1 - p) + p / n := by
    have : 0 ≤ p / n := by positivity
    linarith
  refine ⟨by
    rw [le_div_iff₀ hden]
    linarith [hpn], ?_, ?_, hden⟩
  · apply one_div_le_one_div_of_le (by linarith)
    have : 0 ≤ p / n := by positivity
    linarith
  · rw [div_le_iff₀ hden]
    rw [div_le_iff₀ hn0] at hpn
    have hpn2 : (n : ℝ) * (p / n) = p := mul_div_cancel₀ p (ne_of_gt hn0)
    nlinarith [hp0, hp1, hnR, hpn, hpn2, mul_nonneg (show (0 : ℝ) ≤ (n : ℝ) - 1 by linarith) (show (0 : ℝ) ≤ 1 - p by linarith)]
