import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem eo_run {t : ℝ} (ht : 0 ≤ t) (htN : t ≤ 14) :
    t / 15 ≤ 1 ∧ 0 ≤ t / 15 ∧ t + (14 - t) = 14 ∧ 0 ≤ 14 - t := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem eo_values :
    (231 : ℝ) * 4 = 924 ∧ (924 : ℝ) / 231 = 4 ∧ (924 : ℝ) - 4 = 920 ∧ (4 : ℝ) ≤ 924 := by
  norm_num
private theorem eo_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 225 * (a + b) = 225 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem eo_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1423 * x) / w = 1423 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelRunMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 14 → t / 15 ≤ 1 ∧ 0 ≤ t / 15 ∧ t + (14 - t) = 14 ∧ 0 ≤ 14 - t) ∧ ((231 : ℝ) * 4 = 924 ∧ (924 : ℝ) / 231 = 4 ∧ (924 : ℝ) - 4 = 920 ∧ (4 : ℝ) ≤ 924) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 225 * (a + b) = 225 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1423 * x) / w = 1423 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht htN; exact @eo_run t ht htN
  · exact eo_values
  · intro a b n ha hb h; exact @eo_split a b n ha hb h
  · intro x w hw; exact @eo_scale x w hw
