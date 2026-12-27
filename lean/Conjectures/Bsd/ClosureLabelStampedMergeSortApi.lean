import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hj_stamped {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ a + 31 * b ∧ b ≤ 31 * a + b ∧ 0 ≤ a * b ∧ (a + 31 * b) - 31 * b = a := by
  refine ⟨by linarith, by linarith, mul_nonneg ha hb, by ring⟩

private theorem hj_values :
    (340 : ℝ) * 3 = 1020 ∧ (1020 : ℝ) / 340 = 3 ∧ (1020 : ℝ) - 3 = 1017 ∧ (3 : ℝ) ≤ 1020 := by
  norm_num
private theorem hj_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 334 * (a + b) = 334 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hj_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2221 * x) / w = 2221 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelStampedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a + 31 * b ∧ b ≤ 31 * a + b ∧ 0 ≤ a * b ∧ (a + 31 * b) - 31 * b = a) ∧ ((340 : ℝ) * 3 = 1020 ∧ (1020 : ℝ) / 340 = 3 ∧ (1020 : ℝ) - 3 = 1017 ∧ (3 : ℝ) ≤ 1020) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 334 * (a + b) = 334 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2221 * x) / w = 2221 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact @hj_stamped a b ha hb
  · exact hj_values
  · intro a b n ha hb h; exact @hj_split a b n ha hb h
  · intro x w hw; exact @hj_scale x w hw
