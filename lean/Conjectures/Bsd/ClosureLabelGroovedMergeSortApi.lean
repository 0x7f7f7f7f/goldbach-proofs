import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelGroovedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 47 → t / 48 ≤ 1 ∧ 0 ≤ t / 48 ∧ t + (47 - t) = 47 ∧ 0 ≤ 47 - t) ∧ ((429 : ℝ) * 4 = 1716 ∧ (1716 : ℝ) / 429 = 4 ∧ (1716 : ℝ) - 4 = 1712 ∧ (4 : ℝ) ≤ 1716) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 423 * (a + b) = 423 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2909 * x) / w = 2909 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro _ _ _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intros
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · norm_num
  · intros
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro x w hw
    exact ⟨div_mul_cancel₀ x hw.ne', mul_div_assoc _ _ _, sub_self _, div_one _⟩
