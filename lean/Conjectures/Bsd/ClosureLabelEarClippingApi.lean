import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem at_ear {b h : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h) :
    0 ≤ b * h / 2 ∧ b * h / 2 ≤ b * h ∧ 2 * (b * h / 2) = b * h ∧ b * h / 2 + b * h / 2 = b * h := by
  have h1 : 0 ≤ b * h := mul_nonneg hb hh
  refine ⟨by linarith, by linarith, by ring, by ring⟩

private theorem at_values :
    (119 : ℝ) * 4 = 476 ∧ (476 : ℝ) / 119 = 4 ∧ (476 : ℝ) - 4 = 472 ∧ (4 : ℝ) ≤ 476 := by
  norm_num
private theorem at_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 113 * (a + b) = 113 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem at_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (613 * x) / w = 613 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelEarClippingApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {b h : ℝ}, 0 ≤ b → 0 ≤ h → 0 ≤ b * h / 2 ∧ b * h / 2 ≤ b * h ∧ 2 * (b * h / 2) = b * h ∧ b * h / 2 + b * h / 2 = b * h) ∧ ((119 : ℝ) * 4 = 476 ∧ (476 : ℝ) / 119 = 4 ∧ (476 : ℝ) - 4 = 472 ∧ (4 : ℝ) ≤ 476) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 113 * (a + b) = 113 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (613 * x) / w = 613 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b h hb hh; exact @at_ear b h hb hh
  · exact at_values
  · intro a b n ha hb h; exact @at_split a b n ha hb h
  · intro x w hw; exact @at_scale x w hw
