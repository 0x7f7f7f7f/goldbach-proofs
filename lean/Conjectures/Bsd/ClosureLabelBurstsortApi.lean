import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem cr_burstsort {a g : ℝ} (hg : 0 < g) :
    a ≤ a + g ∧ g / 4 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a := by
  refine ⟨by linarith, by linarith, mul_self_nonneg _, by ring⟩

private theorem cr_values :
    (169 : ℝ) * 4 = 676 ∧ (676 : ℝ) / 169 = 4 ∧ (676 : ℝ) - 4 = 672 ∧ (4 : ℝ) ≤ 676 := by
  norm_num
private theorem cr_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 163 * (a + b) = 163 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem cr_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (953 * x) / w = 953 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelBurstsortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a g : ℝ}, 0 < g → a ≤ a + g ∧ g / 4 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a) ∧ ((169 : ℝ) * 4 = 676 ∧ (676 : ℝ) / 169 = 4 ∧ (676 : ℝ) - 4 = 672 ∧ (4 : ℝ) ≤ 676) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 163 * (a + b) = 163 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (953 * x) / w = 953 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a g hg; exact @cr_burstsort a g hg
  · exact cr_values
  · intro a b n ha hb h; exact @cr_split a b n ha hb h
  · intro x w hw; exact @cr_scale x w hw
