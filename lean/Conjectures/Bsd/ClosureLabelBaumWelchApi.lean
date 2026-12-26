import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelBaumWelchApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {e n : ℝ}, 0 ≤ e → e ≤ n → e ≤ n ∧ 0 ≤ n - e ∧ e + (n - e) = n ∧ e / 10 ≤ n / 10) ∧ ((10 : ℝ) * 4 = 40 ∧ (40 : ℝ) / 10 = 4 ∧ (40 : ℝ) - 4 = 36 ∧ (4 : ℝ) ≤ 40) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 4 * (a + b) = 4 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (9 * x) / w = 9 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intros
  repeat' apply And.intro <;> (intros; first | grind | (repeat' apply And.intro <;> (intros; grind)))
