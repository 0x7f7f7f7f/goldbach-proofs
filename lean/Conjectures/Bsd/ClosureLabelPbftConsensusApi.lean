import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelPbftConsensusApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {f : ℝ}, 0 ≤ f → 2 * f + 1 ≤ 3 * f + 1 ∧ f + 1 ≤ 2 * f + 1 ∧ (2 * f + 1) - (f + 1) = f ∧ 0 ≤ f + 1) ∧ ((83 : ℝ) * 3 = 249 ∧ (249 : ℝ) / 83 = 3 ∧ (249 : ℝ) - 3 = 246 ∧ (3 : ℝ) ≤ 249) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 77 * (a + b) = 77 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (397 * x) / w = 397 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intros
  repeat' apply And.intro <;> (intros; first | (repeat' apply And.intro <;> (intros; first | grind | nlinarith | linarith | ring | (field_simp <;> ring))))
