import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelHonedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a g : ℝ}, 0 < g → a ≤ a + g ∧ g / 48 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a) ∧ ((433 : ℝ) * 4 = 1732 ∧ (1732 : ℝ) / 433 = 4 ∧ (1732 : ℝ) - 4 = 1728 ∧ (4 : ℝ) ≤ 1732) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 427 * (a + b) = 427 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2953 * x) / w = 2953 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro _ _ _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intros
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · norm_num
  · intros
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro x w hw
    exact ⟨div_mul_cancel₀ x hw.ne', mul_div_assoc _ _ _, sub_self _, div_one _⟩
