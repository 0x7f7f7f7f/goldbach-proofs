import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelBarycentricInterpolationApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {w x y : ℝ}, 0 ≤ w → w ≤ 1 → w * x + (1 - w) * y - y = w * (x - y) ∧ w * x + (1 - w) * x = x ∧ (1 - w) + w = 1 ∧ 0 ≤ w * (1 - w)) ∧ ((79 : ℝ) * 3 = 237 ∧ (237 : ℝ) / 79 = 3 ∧ (237 : ℝ) - 3 = 234 ∧ (3 : ℝ) ≤ 237) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 73 * (a + b) = 73 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (373 * x) / w = 373 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intros
  repeat' apply And.intro <;> (intros; first | (repeat' apply And.intro <;> (intros; first | grind | nlinarith | linarith | ring | (field_simp <;> ring))))
