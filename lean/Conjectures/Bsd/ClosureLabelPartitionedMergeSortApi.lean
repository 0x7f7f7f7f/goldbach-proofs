import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelPartitionedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {d : ℝ}, 0 ≤ d → d ≤ 43 → d / 44 ≤ 1 ∧ 0 ≤ d / 44 ∧ d ≤ 44 ∧ 0 ≤ 43 - d) ∧ ((270 : ℝ) * 3 = 810 ∧ (810 : ℝ) / 270 = 3 ∧ (810 : ℝ) - 3 = 807 ∧ (3 : ℝ) ≤ 810) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 264 * (a + b) = 264 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1669 * x) / w = 1669 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd0 hdN
    refine ⟨?_, ?_, by linarith, by linarith⟩
    · rw [div_le_one (by norm_num : (0 : ℝ) < 44)]
      linarith
    · exact div_nonneg hd0 (by norm_num)
  · norm_num
  · intro a b n ha hb hab
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    rw [hab]
  · intro x w hw
    refine ⟨?_, ?_, by ring, by ring⟩
    · field_simp
    · field_simp
