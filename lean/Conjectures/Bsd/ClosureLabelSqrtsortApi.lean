import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem dm_sqrtsort {t : ℝ} (ht : 0 ≤ t) (ht5 : t ≤ 5) :
    t / 5 ≤ 1 ∧ 0 ≤ t / 5 ∧ t + (5 - t) = 5 ∧ 0 ≤ 5 - t := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem dm_values :
    (177 : ℝ) * 4 = 708 ∧ (708 : ℝ) / 177 = 4 ∧ (708 : ℝ) - 4 = 704 ∧ (4 : ℝ) ≤ 708 := by
  norm_num
private theorem dm_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 171 * (a + b) = 171 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem dm_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1013 * x) / w = 1013 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelSqrtsortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 5 → t / 5 ≤ 1 ∧ 0 ≤ t / 5 ∧ t + (5 - t) = 5 ∧ 0 ≤ 5 - t) ∧ ((177 : ℝ) * 4 = 708 ∧ (708 : ℝ) / 177 = 4 ∧ (708 : ℝ) - 4 = 704 ∧ (4 : ℝ) ≤ 708) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 171 * (a + b) = 171 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1013 * x) / w = 1013 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht ht5; exact @dm_sqrtsort t ht ht5
  · exact dm_values
  · intro a b n ha hb h; exact @dm_split a b n ha hb h
  · intro x w hw; exact @dm_scale x w hw
