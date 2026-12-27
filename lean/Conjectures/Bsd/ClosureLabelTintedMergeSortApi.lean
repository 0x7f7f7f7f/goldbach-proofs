import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelTintedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 36 → t / 37 ≤ 1 ∧ 0 ≤ t / 37 ∧ t + (36 - t) = 36 ∧ 0 ≤ 36 - t) ∧ ((363 : ℝ) * 4 = 1452 ∧ (1452 : ℝ) / 363 = 4 ∧ (1452 : ℝ) - 4 = 1448 ∧ (4 : ℝ) ≤ 1452) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 357 * (a + b) = 357 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2383 * x) / w = 2383 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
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
