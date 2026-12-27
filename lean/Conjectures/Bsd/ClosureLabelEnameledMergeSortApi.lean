import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelEnameledMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a + 42 * b ∧ b ≤ 42 * a + b ∧ 0 ≤ a * b ∧ (a + 42 * b) - 42 * b = a) ∧ ((406 : ℝ) * 3 = 1218 ∧ (1218 : ℝ) / 406 = 3 ∧ (1218 : ℝ) - 3 = 1215 ∧ (3 : ℝ) ≤ 1218) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 400 * (a + b) = 400 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2729 * x) / w = 2729 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [mul_nonneg ha hb]
  · norm_num
  · intro a b n ha hb hn
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · linarith
    · rw [hn]
  · intro x w hw
    refine ⟨?_, ?_, ?_, ?_⟩
    · field_simp [ne_of_gt hw]
    · field_simp [ne_of_gt hw]
    · ring
    · ring
