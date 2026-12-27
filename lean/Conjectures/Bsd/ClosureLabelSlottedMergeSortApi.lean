import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem ht_slotted {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / 47 ≤ b / 47 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 47 * a ≤ a + 46 * b := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem ht_values :
    (428 : ℝ) * 3 = 1284 ∧ (1284 : ℝ) / 428 = 3 ∧ (1284 : ℝ) - 3 = 1281 ∧ (3 : ℝ) ≤ 1284 := by
  norm_num
private theorem ht_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 422 * (a + b) = 422 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem ht_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2903 * x) / w = 2903 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelSlottedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 47 ≤ b / 47 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 47 * a ≤ a + 46 * b) ∧ ((428 : ℝ) * 3 = 1284 ∧ (1284 : ℝ) / 428 = 3 ∧ (1284 : ℝ) - 3 = 1281 ∧ (3 : ℝ) ≤ 1284) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 422 * (a + b) = 422 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2903 * x) / w = 2903 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab; exact @ht_slotted a b ha hab
  · exact ht_values
  · intro a b n ha hb h; exact @ht_split a b n ha hb h
  · intro x w hw; exact @ht_scale x w hw
