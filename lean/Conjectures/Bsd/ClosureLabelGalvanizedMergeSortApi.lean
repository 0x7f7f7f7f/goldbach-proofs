import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelGalvanizedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 43 → t / 44 ≤ 1 ∧ 0 ≤ t / 44 ∧ t + (43 - t) = 43 ∧ 0 ≤ 43 - t) ∧ ((405 : ℝ) * 4 = 1620 ∧ (1620 : ℝ) / 405 = 4 ∧ (1620 : ℝ) - 4 = 1616 ∧ (4 : ℝ) ≤ 1620) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 399 * (a + b) = 399 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2719 * x) / w = 2719 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t h0 hup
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
