import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hr_coated {t : ℝ} (ht : 0 ≤ t) (htN : t ≤ 41) :
    t / 42 ≤ 1 ∧ 0 ≤ t / 42 ∧ t + (41 - t) = 41 ∧ 0 ≤ 41 - t := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem hr_values :
    (393 : ℝ) * 4 = 1572 ∧ (1572 : ℝ) / 393 = 4 ∧ (1572 : ℝ) - 4 = 1568 ∧ (4 : ℝ) ≤ 1572 := by
  norm_num
private theorem hr_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 387 * (a + b) = 387 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hr_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2659 * x) / w = 2659 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelCoatedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 41 → t / 42 ≤ 1 ∧ 0 ≤ t / 42 ∧ t + (41 - t) = 41 ∧ 0 ≤ 41 - t) ∧ ((393 : ℝ) * 4 = 1572 ∧ (1572 : ℝ) / 393 = 4 ∧ (1572 : ℝ) - 4 = 1568 ∧ (4 : ℝ) ≤ 1572) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 387 * (a + b) = 387 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2659 * x) / w = 2659 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht htN; exact @hr_coated t ht htN
  · exact hr_values
  · intro a b n ha hb h; exact @hr_split a b n ha hb h
  · intro x w hw; exact @hr_scale x w hw
