import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelSteeledMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 45 ≤ b / 45 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 45 * a ≤ a + 44 * b) ∧ ((416 : ℝ) * 3 = 1248 ∧ (1248 : ℝ) / 416 = 3 ∧ (1248 : ℝ) - 3 = 1245 ∧ (3 : ℝ) ≤ 1248) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 410 * (a + b) = 410 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2801 * x) / w = 2801 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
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
