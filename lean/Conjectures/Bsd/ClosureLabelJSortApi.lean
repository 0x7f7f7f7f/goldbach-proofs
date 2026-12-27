import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem eo_j {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ a + 9 * b ∧ b ≤ 9 * a + b ∧ 0 ≤ a * b ∧ (a + 9 * b) - 9 * b = a := by
  refine ⟨by linarith, by linarith, mul_nonneg ha hb, by ring⟩

private theorem eo_values :
    (208 : ℝ) * 3 = 624 ∧ (624 : ℝ) / 208 = 3 ∧ (624 : ℝ) - 3 = 621 ∧ (3 : ℝ) ≤ 624 := by
  norm_num
private theorem eo_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 202 * (a + b) = 202 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem eo_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1229 * x) / w = 1229 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelJSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a + 9 * b ∧ b ≤ 9 * a + b ∧ 0 ≤ a * b ∧ (a + 9 * b) - 9 * b = a) ∧ ((208 : ℝ) * 3 = 624 ∧ (624 : ℝ) / 208 = 3 ∧ (624 : ℝ) - 3 = 621 ∧ (3 : ℝ) ≤ 624) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 202 * (a + b) = 202 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1229 * x) / w = 1229 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact @eo_j a b ha hb
  · exact eo_values
  · intro a b n ha hb h; exact @eo_split a b n ha hb h
  · intro x w hw; exact @eo_scale x w hw
