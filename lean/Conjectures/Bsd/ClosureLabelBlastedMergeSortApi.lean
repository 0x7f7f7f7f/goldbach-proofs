import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hl_blasted {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ a + 48 * b ∧ b ≤ 48 * a + b ∧ 0 ≤ a * b ∧ (a + 48 * b) - 48 * b = a := by
  refine ⟨by linarith, by linarith, mul_nonneg ha hb, by ring⟩

private theorem hl_values :
    (442 : ℝ) * 3 = 1326 ∧ (1326 : ℝ) / 442 = 3 ∧ (1326 : ℝ) - 3 = 1323 ∧ (3 : ℝ) ≤ 1326 := by
  norm_num
private theorem hl_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 436 * (a + b) = 436 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hl_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (3023 * x) / w = 3023 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelBlastedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a + 48 * b ∧ b ≤ 48 * a + b ∧ 0 ≤ a * b ∧ (a + 48 * b) - 48 * b = a) ∧ ((442 : ℝ) * 3 = 1326 ∧ (1326 : ℝ) / 442 = 3 ∧ (1326 : ℝ) - 3 = 1323 ∧ (3 : ℝ) ≤ 1326) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 436 * (a + b) = 436 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (3023 * x) / w = 3023 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact @hl_blasted a b ha hb
  · exact hl_values
  · intro a b n ha hb h; exact @hl_split a b n ha hb h
  · intro x w hw; exact @hl_scale x w hw
