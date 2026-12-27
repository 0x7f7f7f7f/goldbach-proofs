import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem gr_pipelined {a g : ℝ} (hg : 0 < g) :
    a ≤ a + g ∧ g / 19 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a := by
  refine ⟨by linarith, by linarith, mul_self_nonneg _, by ring⟩

private theorem gr_values :
    (259 : ℝ) * 4 = 1036 ∧ (1036 : ℝ) / 259 = 4 ∧ (1036 : ℝ) - 4 = 1032 ∧ (4 : ℝ) ≤ 1036 := by
  norm_num
private theorem gr_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 253 * (a + b) = 253 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem gr_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1601 * x) / w = 1601 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelPipelinedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a g : ℝ}, 0 < g → a ≤ a + g ∧ g / 19 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a) ∧ ((259 : ℝ) * 4 = 1036 ∧ (1036 : ℝ) / 259 = 4 ∧ (1036 : ℝ) - 4 = 1032 ∧ (4 : ℝ) ≤ 1036) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 253 * (a + b) = 253 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1601 * x) / w = 1601 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a g hg; exact @gr_pipelined a g hg
  · exact gr_values
  · intro a b n ha hb h; exact @gr_split a b n ha hb h
  · intro x w hw; exact @gr_scale x w hw
