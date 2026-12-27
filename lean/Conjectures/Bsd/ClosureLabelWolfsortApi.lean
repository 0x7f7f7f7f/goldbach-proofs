import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelWolfsortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 7 → t / 7 ≤ 1 ∧ 0 ≤ t / 7 ∧ t + (7 - t) = 7 ∧ 0 ≤ 7 - t) ∧ ((189 : ℝ) * 4 = 756 ∧ (756 : ℝ) / 189 = 4 ∧ (756 : ℝ) - 4 = 752 ∧ (4 : ℝ) ≤ 756) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 183 * (a + b) = 183 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1091 * x) / w = 1091 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intros
  repeat' apply And.intro <;> (intros; first | positivity | grind | nlinarith | ring1 | (rw [← add_div, div_self (by linarith)]) | (rw [div_le_iff₀ (by linarith)] <;> nlinarith) | (rw [le_div_iff₀ (by linarith)] <;> nlinarith) | (field_simp (discharger := positivity) <;> ring1) | norm_num)
