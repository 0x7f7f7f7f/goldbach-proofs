import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hn_circular {t : ℝ} (ht : 0 ≤ t) (htN : t ≤ 25) :
    t / 26 ≤ 1 ∧ 0 ≤ t / 26 ∧ t + (25 - t) = 25 ∧ 0 ≤ 25 - t := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem hn_values :
    (297 : ℝ) * 4 = 1188 ∧ (1188 : ℝ) / 297 = 4 ∧ (1188 : ℝ) - 4 = 1184 ∧ (4 : ℝ) ≤ 1188 := by
  norm_num
private theorem hn_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 291 * (a + b) = 291 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hn_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1889 * x) / w = 1889 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelCircularMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 25 → t / 26 ≤ 1 ∧ 0 ≤ t / 26 ∧ t + (25 - t) = 25 ∧ 0 ≤ 25 - t) ∧ ((297 : ℝ) * 4 = 1188 ∧ (1188 : ℝ) / 297 = 4 ∧ (1188 : ℝ) - 4 = 1184 ∧ (4 : ℝ) ≤ 1188) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 291 * (a + b) = 291 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1889 * x) / w = 1889 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht htN; exact @hn_circular t ht htN
  · exact hn_values
  · intro a b n ha hb h; exact @hn_split a b n ha hb h
  · intro x w hw; exact @hn_scale x w hw
