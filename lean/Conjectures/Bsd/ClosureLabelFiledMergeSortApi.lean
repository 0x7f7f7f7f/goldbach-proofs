import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelFiledMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 48 → t / 49 ≤ 1 ∧ 0 ≤ t / 49 ∧ t + (48 - t) = 48 ∧ 0 ≤ 48 - t) ∧ ((435 : ℝ) * 4 = 1740 ∧ (1740 : ℝ) / 435 = 4 ∧ (1740 : ℝ) - 4 = 1736 ∧ (4 : ℝ) ≤ 1740) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 429 * (a + b) = 429 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2963 * x) / w = 2963 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intros
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | nlinarith | positivity
  · norm_num
  · intro a b n ha hb hab
    exact ⟨by linarith, by linarith, by linarith, by rw [hab]⟩
  · intro x w hw
    exact ⟨div_mul_cancel₀ _ hw.ne', mul_div_assoc _ _ _, sub_self _, div_one _⟩
