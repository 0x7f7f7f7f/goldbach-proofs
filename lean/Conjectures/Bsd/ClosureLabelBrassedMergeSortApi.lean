import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelBrassedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a g : ℝ}, 0 < g → a ≤ a + g ∧ g / 45 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a) ∧ ((415 : ℝ) * 4 = 1660 ∧ (1660 : ℝ) / 415 = 4 ∧ (1660 : ℝ) - 4 = 1656 ∧ (4 : ℝ) ≤ 1660) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 409 * (a + b) = 409 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2797 * x) / w = 2797 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a g hg
    refine ⟨by linarith, by linarith, by positivity, by ring⟩
  · norm_num
  · intro a b n ha hb hab
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    rw [hab]
  · intro x w hw
    refine ⟨?_, ?_, by ring, by ring⟩
    · field_simp
    · field_simp
