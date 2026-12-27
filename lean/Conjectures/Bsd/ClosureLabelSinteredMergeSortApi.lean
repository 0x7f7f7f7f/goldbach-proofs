import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelSinteredMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a g : ℝ}, 0 < g → a ≤ a + g ∧ g / 46 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a) ∧ ((421 : ℝ) * 4 = 1684 ∧ (1684 : ℝ) / 421 = 4 ∧ (1684 : ℝ) - 4 = 1680 ∧ (4 : ℝ) ≤ 1684) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 415 * (a + b) = 415 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2843 * x) / w = 2843 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a g hg
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [mul_self_nonneg g]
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
