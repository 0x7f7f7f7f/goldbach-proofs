import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem ap_pancake {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) * (a + b) = a * a + 2 * a * b + b * b ∧ a * a ≤ (a + b) * (a + b) ∧ 0 ≤ a * b ∧ (a + b) - a = b := by
  refine ⟨by ring, by nlinarith [mul_nonneg ha hb, mul_self_nonneg b], mul_nonneg ha hb, by ring⟩

private theorem ap_values :
    (143 : ℝ) * 4 = 572 ∧ (572 : ℝ) / 143 = 4 ∧ (572 : ℝ) - 4 = 568 ∧ (4 : ℝ) ≤ 572 := by
  norm_num
private theorem ap_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 137 * (a + b) = 137 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem ap_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (769 * x) / w = 769 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelPancakeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → (a + b) * (a + b) = a * a + 2 * a * b + b * b ∧ a * a ≤ (a + b) * (a + b) ∧ 0 ≤ a * b ∧ (a + b) - a = b) ∧ ((143 : ℝ) * 4 = 572 ∧ (572 : ℝ) / 143 = 4 ∧ (572 : ℝ) - 4 = 568 ∧ (4 : ℝ) ≤ 572) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 137 * (a + b) = 137 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (769 * x) / w = 769 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact @ap_pancake a b ha hb
  · exact ap_values
  · intro a b n ha hb h; exact @ap_split a b n ha hb h
  · intro x w hw; exact @ap_scale x w hw
