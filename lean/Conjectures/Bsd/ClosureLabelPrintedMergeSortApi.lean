import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelPrintedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 34 ≤ b / 34 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 34 * a ≤ a + 33 * b) ∧ ((350 : ℝ) * 3 = 1050 ∧ (1050 : ℝ) / 350 = 3 ∧ (1050 : ℝ) - 3 = 1047 ∧ (3 : ℝ) ≤ 1050) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 344 * (a + b) = 344 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2293 * x) / w = 2293 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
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
