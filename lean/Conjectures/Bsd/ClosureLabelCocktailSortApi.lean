import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem bh_cocktail {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * (1 - t) ≤ 1 - t ∧ 0 ≤ (1 - t) * (1 - t) ∧ t + (1 - t) = 1 ∧ t * t ≤ 1 := by
  refine ⟨by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)], mul_self_nonneg _, by ring, by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]⟩

private theorem bh_values :
    (147 : ℝ) * 4 = 588 ∧ (588 : ℝ) / 147 = 4 ∧ (588 : ℝ) - 4 = 584 ∧ (4 : ℝ) ≤ 588 := by
  norm_num
private theorem bh_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 141 * (a + b) = 141 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem bh_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (809 * x) / w = 809 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelCocktailSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → (1 - t) * (1 - t) ≤ 1 - t ∧ 0 ≤ (1 - t) * (1 - t) ∧ t + (1 - t) = 1 ∧ t * t ≤ 1) ∧ ((147 : ℝ) * 4 = 588 ∧ (588 : ℝ) / 147 = 4 ∧ (588 : ℝ) - 4 = 584 ∧ (4 : ℝ) ≤ 588) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 141 * (a + b) = 141 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (809 * x) / w = 809 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht ht1; exact @bh_cocktail t ht ht1
  · exact bh_values
  · intro a b n ha hb h; exact @bh_split a b n ha hb h
  · intro x w hw; exact @bh_scale x w hw
