import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelColumnsortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ c ∧ a ≤ (a + 5 * c) / 6 ∧ (a + 5 * c) / 6 ≤ c ∧ 0 ≤ c - a) ∧ ((185 : ℝ) * 4 = 740 ∧ (740 : ℝ) / 185 = 4 ∧ (740 : ℝ) - 4 = 736 ∧ (4 : ℝ) ≤ 740) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 179 * (a + b) = 179 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1061 * x) / w = 1061 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intros
  repeat' apply And.intro <;> (intros; first | positivity | grind | nlinarith | ring1 | (rw [← add_div, div_self (by linarith)]) | (rw [div_le_iff₀ (by linarith)] <;> nlinarith) | (rw [le_div_iff₀ (by linarith)] <;> nlinarith) | (field_simp (discharger := positivity) <;> ring1) | norm_num)
