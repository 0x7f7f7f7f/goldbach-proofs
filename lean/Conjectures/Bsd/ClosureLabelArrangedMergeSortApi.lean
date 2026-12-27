import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelArrangedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {d : ℝ}, 0 ≤ d → d ≤ 65 → d / 66 ≤ 1 ∧ 0 ≤ d / 66 ∧ d ≤ 66 ∧ 0 ≤ 65 - d) ∧ ((336 : ℝ) * 3 = 1008 ∧ (1008 : ℝ) / 336 = 3 ∧ (1008 : ℝ) - 3 = 1005 ∧ (3 : ℝ) ≤ 1008) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 330 * (a + b) = 330 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2179 * x) / w = 2179 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro _ _ _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intros
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · norm_num
  · intros
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro x w hw
    exact ⟨div_mul_cancel₀ x hw.ne', mul_div_assoc _ _ _, sub_self _, div_one _⟩
