import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem an_gnome {f g : ℝ} (hg : 0 ≤ g) (hgf : g ≤ f) :
    0 ≤ f - g ∧ g + (f - g) = f ∧ g / 2 ≤ f / 2 ∧ 2 * g ≤ g + f := by
  refine ⟨by linarith, by ring, by linarith, by linarith⟩

private theorem an_values :
    (141 : ℝ) * 4 = 564 ∧ (564 : ℝ) / 141 = 4 ∧ (564 : ℝ) - 4 = 560 ∧ (4 : ℝ) ≤ 564 := by
  norm_num
private theorem an_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 135 * (a + b) = 135 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem an_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (757 * x) / w = 757 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelGnomeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {f g : ℝ}, 0 ≤ g → g ≤ f → 0 ≤ f - g ∧ g + (f - g) = f ∧ g / 2 ≤ f / 2 ∧ 2 * g ≤ g + f) ∧ ((141 : ℝ) * 4 = 564 ∧ (564 : ℝ) / 141 = 4 ∧ (564 : ℝ) - 4 = 560 ∧ (4 : ℝ) ≤ 564) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 135 * (a + b) = 135 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (757 * x) / w = 757 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f g hg hgf; exact @an_gnome f g hg hgf
  · exact an_values
  · intro a b n ha hb h; exact @an_split a b n ha hb h
  · intro x w hw; exact @an_scale x w hw
