import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hh_speckled {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ a + 36 * b ∧ b ≤ 36 * a + b ∧ 0 ≤ a * b ∧ (a + 36 * b) - 36 * b = a := by
  refine ⟨by linarith, by linarith, mul_nonneg ha hb, by ring⟩

private theorem hh_values :
    (370 : ℝ) * 3 = 1110 ∧ (1110 : ℝ) / 370 = 3 ∧ (1110 : ℝ) - 3 = 1107 ∧ (3 : ℝ) ≤ 1110 := by
  norm_num
private theorem hh_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 364 * (a + b) = 364 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hh_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2437 * x) / w = 2437 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelSpeckledMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a + 36 * b ∧ b ≤ 36 * a + b ∧ 0 ≤ a * b ∧ (a + 36 * b) - 36 * b = a) ∧ ((370 : ℝ) * 3 = 1110 ∧ (1110 : ℝ) / 370 = 3 ∧ (1110 : ℝ) - 3 = 1107 ∧ (3 : ℝ) ≤ 1110) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 364 * (a + b) = 364 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2437 * x) / w = 2437 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact @hh_speckled a b ha hb
  · exact hh_values
  · intro a b n ha hb h; exact @hh_split a b n ha hb h
  · intro x w hw; exact @hh_scale x w hw
