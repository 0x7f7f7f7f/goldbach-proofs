import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelChamferedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {d : ℝ}, 0 ≤ d → d ≤ 97 → d / 98 ≤ 1 ∧ 0 ≤ d / 98 ∧ d ≤ 98 ∧ 0 ≤ 97 - d) ∧ ((432 : ℝ) * 3 = 1296 ∧ (1296 : ℝ) / 432 = 3 ∧ (1296 : ℝ) - 3 = 1293 ∧ (3 : ℝ) ≤ 1296) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 426 * (a + b) = 426 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2939 * x) / w = 2939 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d h0 hup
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
