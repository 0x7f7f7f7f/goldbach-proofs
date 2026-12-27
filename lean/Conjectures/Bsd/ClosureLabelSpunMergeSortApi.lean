import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelSpunMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ c ∧ a ≤ (a + 47 * c) / 48 ∧ (a + 47 * c) / 48 ≤ c ∧ 0 ≤ c - a) ∧ ((437 : ℝ) * 4 = 1748 ∧ (1748 : ℝ) / 437 = 4 ∧ (1748 : ℝ) - 4 = 1744 ∧ (4 : ℝ) ≤ 1748) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 431 * (a + b) = 431 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2971 * x) / w = 2971 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c h
    exact ⟨h, by linarith, by linarith, by linarith⟩
  · norm_num
  · intro a b n ha hb h
    exact ⟨by linarith, by linarith, by linarith, by rw [h]⟩
  · intro x w hw
    have hw' : w ≠ 0 := ne_of_gt hw
    exact ⟨div_mul_cancel₀ x hw', mul_div_assoc 2971 x w, sub_self _, div_one x⟩
