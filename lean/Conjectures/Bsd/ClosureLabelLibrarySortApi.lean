import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem bm_library {f g : ℝ} (hg : 0 ≤ g) (hgf : g ≤ f) :
    0 ≤ f - g ∧ g + (f - g) = f ∧ g / 2 ≤ f / 2 ∧ 2 * g ≤ g + f := by
  refine ⟨by linarith, by ring, by linarith, by linarith⟩

private theorem bm_values :
    (152 : ℝ) * 3 = 456 ∧ (456 : ℝ) / 152 = 3 ∧ (456 : ℝ) - 3 = 453 ∧ (3 : ℝ) ≤ 456 := by
  norm_num
private theorem bm_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 146 * (a + b) = 146 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem bm_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (829 * x) / w = 829 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelLibrarySortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {f g : ℝ}, 0 ≤ g → g ≤ f → 0 ≤ f - g ∧ g + (f - g) = f ∧ g / 2 ≤ f / 2 ∧ 2 * g ≤ g + f) ∧ ((152 : ℝ) * 3 = 456 ∧ (456 : ℝ) / 152 = 3 ∧ (456 : ℝ) - 3 = 453 ∧ (3 : ℝ) ≤ 456) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 146 * (a + b) = 146 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (829 * x) / w = 829 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f g hg hgf; exact @bm_library f g hg hgf
  · exact bm_values
  · intro a b n ha hb h; exact @bm_split a b n ha hb h
  · intro x w hw; exact @bm_scale x w hw
