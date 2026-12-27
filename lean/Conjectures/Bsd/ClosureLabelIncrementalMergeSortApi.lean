import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelIncrementalMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 21 → t / 22 ≤ 1 ∧ 0 ≤ t / 22 ∧ t + (21 - t) = 21 ∧ 0 ≤ 21 - t) ∧ ((273 : ℝ) * 4 = 1092 ∧ (1092 : ℝ) / 273 = 4 ∧ (1092 : ℝ) - 4 = 1088 ∧ (4 : ℝ) ≤ 1092) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 267 * (a + b) = 267 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1699 * x) / w = 1699 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht0 htN
    refine ⟨?_, ?_, by ring, by linarith⟩
    · rw [div_le_one (by norm_num : (0 : ℝ) < 22)]
      linarith
    · exact div_nonneg ht0 (by norm_num)
  · norm_num
  · intro a b n ha hb hab
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    rw [hab]
  · intro x w hw
    refine ⟨?_, ?_, by ring, by ring⟩
    · field_simp
    · field_simp
