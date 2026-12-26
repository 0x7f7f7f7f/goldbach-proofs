import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelBeamSearchApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {k n : ℝ}, 0 ≤ k → k ≤ n → k ≤ n ∧ 0 ≤ n - k ∧ k + (n - k) = n ∧ k / 6 ≤ n / 6) ∧ ((5 : ℝ) * 4 = 20 ∧ (20 : ℝ) / 5 = 4 ∧ (20 : ℝ) - 4 = 16 ∧ (4 : ℝ) ≤ 20) ∧ (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a + b ∧ b ≤ a + b ∧ (a + b) - b = a ∧ a + 2 * b = a + b + b) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (5 * x) / w = 5 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intros
  repeat' apply And.intro <;> (intros; first | grind | (repeat' apply And.intro <;> (intros; grind)))
