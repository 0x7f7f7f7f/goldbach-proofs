import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelTapeMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 12 ≤ b / 12 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 12 * a ≤ a + 11 * b) ∧ ((218 : ℝ) * 3 = 654 ∧ (654 : ℝ) / 218 = 3 ∧ (654 : ℝ) - 3 = 651 ∧ (3 : ℝ) ≤ 654) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 212 * (a + b) = 212 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1297 * x) / w = 1297 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab
    refine ⟨div_le_div_of_nonneg_right hab (by norm_num), by linarith, by ring, by linarith⟩
  · norm_num
  · intro a b n ha hb hab
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    rw [hab]
  · intro x w hw
    refine ⟨?_, ?_, by ring, by ring⟩
    · field_simp
    · field_simp
