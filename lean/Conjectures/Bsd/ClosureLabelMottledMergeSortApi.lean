import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelMottledMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ c ∧ a ≤ (a + 36 * c) / 37 ∧ (a + 36 * c) / 37 ≤ c ∧ 0 ≤ c - a) ∧ ((371 : ℝ) * 4 = 1484 ∧ (1484 : ℝ) / 371 = 4 ∧ (1484 : ℝ) - 4 = 1480 ∧ (4 : ℝ) ≤ 1484) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 365 * (a + b) = 365 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2441 * x) / w = 2441 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro _ _ _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intros
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · norm_num
  · intros
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro x w hw
    exact ⟨div_mul_cancel₀ x hw.ne', mul_div_assoc _ _ _, sub_self _, div_one _⟩
