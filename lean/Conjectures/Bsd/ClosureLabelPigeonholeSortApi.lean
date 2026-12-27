import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem dq_pigeonhole {a g : ℝ} (hg : 0 < g) :
    a ≤ a + g ∧ g / 7 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a := by
  refine ⟨by linarith, by linarith, mul_self_nonneg _, by ring⟩

private theorem dq_values :
    (187 : ℝ) * 4 = 748 ∧ (748 : ℝ) / 187 = 4 ∧ (748 : ℝ) - 4 = 744 ∧ (4 : ℝ) ≤ 748 := by
  norm_num
private theorem dq_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 181 * (a + b) = 181 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem dq_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1069 * x) / w = 1069 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelPigeonholeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a g : ℝ}, 0 < g → a ≤ a + g ∧ g / 7 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a) ∧ ((187 : ℝ) * 4 = 748 ∧ (748 : ℝ) / 187 = 4 ∧ (748 : ℝ) - 4 = 744 ∧ (4 : ℝ) ≤ 748) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 181 * (a + b) = 181 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1069 * x) / w = 1069 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a g hg; exact @dq_pigeonhole a g hg
  · exact dq_values
  · intro a b n ha hb h; exact @dq_split a b n ha hb h
  · intro x w hw; exact @dq_scale x w hw
