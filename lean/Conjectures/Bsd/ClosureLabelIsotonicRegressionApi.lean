import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelIsotonicRegressionApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, a ≤ b → (a + b) / 2 ≤ b ∧ a ≤ (a + b) / 2 ∧ (a + b) / 2 + (a + b) / 2 = a + b ∧ b - (a + b) / 2 = (b - a) / 2) ∧ ((84 : ℝ) * 4 = 336 ∧ (336 : ℝ) / 84 = 4 ∧ (336 : ℝ) - 4 = 332 ∧ (4 : ℝ) ≤ 336) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 78 * (a + b) = 78 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (401 * x) / w = 401 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intros
  repeat' apply And.intro <;> (intros; grind)
