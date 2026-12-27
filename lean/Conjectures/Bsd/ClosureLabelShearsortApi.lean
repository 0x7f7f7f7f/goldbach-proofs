import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelShearsortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a + 5 * b ∧ b ≤ 5 * a + b ∧ 0 ≤ a * b ∧ (a + 5 * b) - 5 * b = a) ∧ ((184 : ℝ) * 3 = 552 ∧ (552 : ℝ) / 184 = 3 ∧ (552 : ℝ) - 3 = 549 ∧ (3 : ℝ) ≤ 552) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 178 * (a + b) = 178 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1051 * x) / w = 1051 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intros
  repeat' apply And.intro <;> (intros; first | positivity | grind | nlinarith | ring1 | (rw [← add_div, div_self (by linarith)]) | (rw [div_le_iff₀ (by linarith)] <;> nlinarith) | (rw [le_div_iff₀ (by linarith)] <;> nlinarith) | (field_simp (discharger := positivity) <;> ring1) | norm_num)
