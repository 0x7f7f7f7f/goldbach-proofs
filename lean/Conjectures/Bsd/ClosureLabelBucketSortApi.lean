import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem ao_bucket {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * (1 - t) ≤ 1 - t ∧ 0 ≤ (1 - t) * (1 - t) ∧ t + (1 - t) = 1 ∧ t * t ≤ 1 := by
  refine ⟨by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)], mul_self_nonneg _, by ring, by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]⟩

private theorem ao_values :
    (129 : ℝ) * 4 = 516 ∧ (516 : ℝ) / 129 = 4 ∧ (516 : ℝ) - 4 = 512 ∧ (4 : ℝ) ≤ 516 := by
  norm_num
private theorem ao_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 123 * (a + b) = 123 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem ao_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (673 * x) / w = 673 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelBucketSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → (1 - t) * (1 - t) ≤ 1 - t ∧ 0 ≤ (1 - t) * (1 - t) ∧ t + (1 - t) = 1 ∧ t * t ≤ 1) ∧ ((129 : ℝ) * 4 = 516 ∧ (516 : ℝ) / 129 = 4 ∧ (516 : ℝ) - 4 = 512 ∧ (4 : ℝ) ≤ 516) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 123 * (a + b) = 123 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (673 * x) / w = 673 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht ht1; exact @ao_bucket t ht ht1
  · exact ao_values
  · intro a b n ha hb h; exact @ao_split a b n ha hb h
  · intro x w hw; exact @ao_scale x w hw
