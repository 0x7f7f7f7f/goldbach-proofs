import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hf_waxed {t : ℝ} (ht : 0 ≤ t) (htN : t ≤ 39) :
    t / 40 ≤ 1 ∧ 0 ≤ t / 40 ∧ t + (39 - t) = 39 ∧ 0 ≤ 39 - t := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem hf_values :
    (381 : ℝ) * 4 = 1524 ∧ (1524 : ℝ) / 381 = 4 ∧ (1524 : ℝ) - 4 = 1520 ∧ (4 : ℝ) ≤ 1524 := by
  norm_num
private theorem hf_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 375 * (a + b) = 375 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hf_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2549 * x) / w = 2549 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelWaxedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 39 → t / 40 ≤ 1 ∧ 0 ≤ t / 40 ∧ t + (39 - t) = 39 ∧ 0 ≤ 39 - t) ∧ ((381 : ℝ) * 4 = 1524 ∧ (1524 : ℝ) / 381 = 4 ∧ (1524 : ℝ) - 4 = 1520 ∧ (4 : ℝ) ≤ 1524) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 375 * (a + b) = 375 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2549 * x) / w = 2549 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht htN; exact @hf_waxed t ht htN
  · exact hf_values
  · intro a b n ha hb h; exact @hf_split a b n ha hb h
  · intro x w hw; exact @hf_scale x w hw
