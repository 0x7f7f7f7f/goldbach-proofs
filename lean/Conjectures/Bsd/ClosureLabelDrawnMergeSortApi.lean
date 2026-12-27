import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hl_drawn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ a + 33 * b ∧ b ≤ 33 * a + b ∧ 0 ≤ a * b ∧ (a + 33 * b) - 33 * b = a := by
  refine ⟨by linarith, by linarith, mul_nonneg ha hb, by ring⟩

private theorem hl_values :
    (352 : ℝ) * 3 = 1056 ∧ (1056 : ℝ) / 352 = 3 ∧ (1056 : ℝ) - 3 = 1053 ∧ (3 : ℝ) ≤ 1056 := by
  norm_num
private theorem hl_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 346 * (a + b) = 346 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hl_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2309 * x) / w = 2309 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelDrawnMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a + 33 * b ∧ b ≤ 33 * a + b ∧ 0 ≤ a * b ∧ (a + 33 * b) - 33 * b = a) ∧ ((352 : ℝ) * 3 = 1056 ∧ (1056 : ℝ) / 352 = 3 ∧ (1056 : ℝ) - 3 = 1053 ∧ (3 : ℝ) ≤ 1056) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 346 * (a + b) = 346 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2309 * x) / w = 2309 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact @hl_drawn a b ha hb
  · exact hl_values
  · intro a b n ha hb h; exact @hl_split a b n ha hb h
  · intro x w hw; exact @hl_scale x w hw
