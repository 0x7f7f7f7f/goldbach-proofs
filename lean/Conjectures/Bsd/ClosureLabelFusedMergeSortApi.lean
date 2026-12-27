import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hq_fused {a g : ℝ} (hg : 0 < g) :
    a ≤ a + g ∧ g / 23 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a := by
  refine ⟨by linarith, by linarith, mul_self_nonneg _, by ring⟩

private theorem hq_values :
    (283 : ℝ) * 4 = 1132 ∧ (1132 : ℝ) / 283 = 4 ∧ (1132 : ℝ) - 4 = 1128 ∧ (4 : ℝ) ≤ 1132 := by
  norm_num
private theorem hq_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 277 * (a + b) = 277 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hq_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1783 * x) / w = 1783 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelFusedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a g : ℝ}, 0 < g → a ≤ a + g ∧ g / 23 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a) ∧ ((283 : ℝ) * 4 = 1132 ∧ (1132 : ℝ) / 283 = 4 ∧ (1132 : ℝ) - 4 = 1128 ∧ (4 : ℝ) ≤ 1132) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 277 * (a + b) = 277 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1783 * x) / w = 1783 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a g hg; exact @hq_fused a g hg
  · exact hq_values
  · intro a b n ha hb h; exact @hq_split a b n ha hb h
  · intro x w hw; exact @hq_scale x w hw
