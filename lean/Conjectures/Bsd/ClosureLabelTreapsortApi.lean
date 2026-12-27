import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelTreapsortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 7 ≤ b / 7 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 7 * a ≤ a + 6 * b) ∧ ((188 : ℝ) * 3 = 564 ∧ (564 : ℝ) / 188 = 3 ∧ (564 : ℝ) - 3 = 561 ∧ (3 : ℝ) ≤ 564) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 182 * (a + b) = 182 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1087 * x) / w = 1087 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intros
  repeat' apply And.intro <;> (intros; first | positivity | grind | nlinarith | ring1 | (rw [← add_div, div_self (by linarith)]) | (rw [div_le_iff₀ (by linarith)] <;> nlinarith) | (rw [le_div_iff₀ (by linarith)] <;> nlinarith) | (field_simp (discharger := positivity) <;> ring1) | norm_num)
