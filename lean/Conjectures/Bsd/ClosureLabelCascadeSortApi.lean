import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem eq_cascade {a g : ℝ} (hg : 0 < g) :
    a ≤ a + g ∧ g / 8 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a := by
  refine ⟨by linarith, by linarith, mul_self_nonneg _, by ring⟩

private theorem eq_values :
    (193 : ℝ) * 4 = 772 ∧ (772 : ℝ) / 193 = 4 ∧ (772 : ℝ) - 4 = 768 ∧ (4 : ℝ) ≤ 772 := by
  norm_num
private theorem eq_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 187 * (a + b) = 187 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem eq_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1109 * x) / w = 1109 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelCascadeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a g : ℝ}, 0 < g → a ≤ a + g ∧ g / 8 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a) ∧ ((193 : ℝ) * 4 = 772 ∧ (772 : ℝ) / 193 = 4 ∧ (772 : ℝ) - 4 = 768 ∧ (4 : ℝ) ≤ 772) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 187 * (a + b) = 187 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1109 * x) / w = 1109 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a g hg; exact @eq_cascade a g hg
  · exact eq_values
  · intro a b n ha hb h; exact @eq_split a b n ha hb h
  · intro x w hw; exact @eq_scale x w hw
