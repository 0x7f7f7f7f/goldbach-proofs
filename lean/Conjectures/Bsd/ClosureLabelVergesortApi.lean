import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem dm_vergesort {t : ℝ} (ht : 0 ≤ t) (ht6 : t ≤ 6) :
    t / 6 ≤ 1 ∧ 0 ≤ t / 6 ∧ t + (6 - t) = 6 ∧ 0 ≤ 6 - t := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem dm_values :
    (183 : ℝ) * 4 = 732 ∧ (732 : ℝ) / 183 = 4 ∧ (732 : ℝ) - 4 = 728 ∧ (4 : ℝ) ≤ 732 := by
  norm_num
private theorem dm_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 177 * (a + b) = 177 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem dm_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1049 * x) / w = 1049 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelVergesortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 6 → t / 6 ≤ 1 ∧ 0 ≤ t / 6 ∧ t + (6 - t) = 6 ∧ 0 ≤ 6 - t) ∧ ((183 : ℝ) * 4 = 732 ∧ (732 : ℝ) / 183 = 4 ∧ (732 : ℝ) - 4 = 728 ∧ (4 : ℝ) ≤ 732) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 177 * (a + b) = 177 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1049 * x) / w = 1049 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht ht6; exact @dm_vergesort t ht ht6
  · exact dm_values
  · intro a b n ha hb h; exact @dm_split a b n ha hb h
  · intro x w hw; exact @dm_scale x w hw
