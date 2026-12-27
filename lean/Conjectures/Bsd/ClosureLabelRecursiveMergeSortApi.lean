import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem ei_recursive {t : ℝ} (ht : 0 ≤ t) (htN : t ≤ 13) :
    t / 14 ≤ 1 ∧ 0 ≤ t / 14 ∧ t + (13 - t) = 13 ∧ 0 ≤ 13 - t := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem ei_values :
    (225 : ℝ) * 4 = 900 ∧ (900 : ℝ) / 225 = 4 ∧ (900 : ℝ) - 4 = 896 ∧ (4 : ℝ) ≤ 900 := by
  norm_num
private theorem ei_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 219 * (a + b) = 219 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem ei_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1361 * x) / w = 1361 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelRecursiveMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 13 → t / 14 ≤ 1 ∧ 0 ≤ t / 14 ∧ t + (13 - t) = 13 ∧ 0 ≤ 13 - t) ∧ ((225 : ℝ) * 4 = 900 ∧ (900 : ℝ) / 225 = 4 ∧ (900 : ℝ) - 4 = 896 ∧ (4 : ℝ) ≤ 900) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 219 * (a + b) = 219 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1361 * x) / w = 1361 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht htN; exact @ei_recursive t ht htN
  · exact ei_values
  · intro a b n ha hb h; exact @ei_split a b n ha hb h
  · intro x w hw; exact @ei_scale x w hw
