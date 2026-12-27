import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelBrazedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 46 ≤ b / 46 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 46 * a ≤ a + 45 * b) ∧ ((422 : ℝ) * 3 = 1266 ∧ (1266 : ℝ) / 422 = 3 ∧ (1266 : ℝ) - 3 = 1263 ∧ (3 : ℝ) ≤ 1266) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 416 * (a + b) = 416 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2851 * x) / w = 2851 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intros
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | nlinarith | positivity
  · norm_num
  · intro a b n ha hb hab
    exact ⟨by linarith, by linarith, by linarith, by rw [hab]⟩
  · intro x w hw
    exact ⟨div_mul_cancel₀ _ hw.ne', mul_div_assoc _ _ _, sub_self _, div_one _⟩
