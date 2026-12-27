import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelAnodizedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 43 ≤ b / 43 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 43 * a ≤ a + 42 * b) ∧ ((404 : ℝ) * 3 = 1212 ∧ (1212 : ℝ) / 404 = 3 ∧ (1212 : ℝ) - 3 = 1209 ∧ (3 : ℝ) ≤ 1212) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 398 * (a + b) = 398 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2713 * x) / w = 2713 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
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
