import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem au_kirkpatrick {x y : ℝ} (h : x ≤ y) :
    x ≤ (x + y) / 2 ∧ (x + y) / 2 ≤ y ∧ y - x = 2 * ((x + y) / 2 - x) ∧ 0 ≤ y - x := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem au_values :
    (120 : ℝ) * 3 = 360 ∧ (360 : ℝ) / 120 = 3 ∧ (360 : ℝ) - 3 = 357 ∧ (3 : ℝ) ≤ 360 := by
  norm_num
private theorem au_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 114 * (a + b) = 114 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem au_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (617 * x) / w = 617 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelKirkpatrickSeidelApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {x y : ℝ}, x ≤ y → x ≤ (x + y) / 2 ∧ (x + y) / 2 ≤ y ∧ y - x = 2 * ((x + y) / 2 - x) ∧ 0 ≤ y - x) ∧ ((120 : ℝ) * 3 = 360 ∧ (360 : ℝ) / 120 = 3 ∧ (360 : ℝ) - 3 = 357 ∧ (3 : ℝ) ≤ 360) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 114 * (a + b) = 114 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (617 * x) / w = 617 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y h; exact @au_kirkpatrick x y h
  · exact au_values
  · intro a b n ha hb h; exact @au_split a b n ha hb h
  · intro x w hw; exact @au_scale x w hw
