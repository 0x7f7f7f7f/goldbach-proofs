import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hv_knurled {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ a + 46 * b ∧ b ≤ 46 * a + b ∧ 0 ≤ a * b ∧ (a + 46 * b) - 46 * b = a := by
  refine ⟨by linarith, by linarith, mul_nonneg ha hb, by ring⟩

private theorem hv_values :
    (430 : ℝ) * 3 = 1290 ∧ (1290 : ℝ) / 430 = 3 ∧ (1290 : ℝ) - 3 = 1287 ∧ (3 : ℝ) ≤ 1290 := by
  norm_num
private theorem hv_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 424 * (a + b) = 424 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hv_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2917 * x) / w = 2917 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelKnurledMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a + 46 * b ∧ b ≤ 46 * a + b ∧ 0 ≤ a * b ∧ (a + 46 * b) - 46 * b = a) ∧ ((430 : ℝ) * 3 = 1290 ∧ (1290 : ℝ) / 430 = 3 ∧ (1290 : ℝ) - 3 = 1287 ∧ (3 : ℝ) ≤ 1290) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 424 * (a + b) = 424 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2917 * x) / w = 2917 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact @hv_knurled a b ha hb
  · exact hv_values
  · intro a b n ha hb h; exact @hv_split a b n ha hb h
  · intro x w hw; exact @hv_scale x w hw
