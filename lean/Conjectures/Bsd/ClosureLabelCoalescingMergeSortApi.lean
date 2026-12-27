import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelCoalescingMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a g : ℝ}, 0 < g → a ≤ a + g ∧ g / 21 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a) ∧ ((271 : ℝ) * 4 = 1084 ∧ (1084 : ℝ) / 271 = 4 ∧ (1084 : ℝ) - 4 = 1080 ∧ (4 : ℝ) ≤ 1084) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 265 * (a + b) = 265 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1693 * x) / w = 1693 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intros
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linarith | exact mul_self_nonneg _ | exact mul_nonneg (by assumption) (by assumption) | ring
  · norm_num
  · intro a b n ha hb he
    exact ⟨by linarith, by linarith, by linarith, by rw [he]⟩
  · intro x w hw
    exact ⟨div_mul_cancel₀ _ hw.ne', mul_div_assoc _ _ _, sub_self _, div_one _⟩
