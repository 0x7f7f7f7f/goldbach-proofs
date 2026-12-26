import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelBicgstabApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {r w : ℝ}, 0 ≤ r → 0 ≤ w → w ≤ 1 → (1 - w) * r ≤ r ∧ w * r ≤ r ∧ (1 - w) * r + w * r = r ∧ r - w * r = (1 - w) * r) ∧ ((77 : ℝ) * 3 = 231 ∧ (231 : ℝ) / 77 = 3 ∧ (231 : ℝ) - 3 = 228 ∧ (3 : ℝ) ≤ 231) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 71 * (a + b) = 71 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (359 * x) / w = 359 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intros
  repeat' apply And.intro <;> (intros; first | (repeat' apply And.intro <;> (intros; first | grind | nlinarith | linarith | ring | (field_simp <;> ring))))
