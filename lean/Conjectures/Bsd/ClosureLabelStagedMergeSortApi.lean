import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hp_staged {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ a + 20 * b ∧ b ≤ 20 * a + b ∧ 0 ≤ a * b ∧ (a + 20 * b) - 20 * b = a := by
  refine ⟨by linarith, by linarith, mul_nonneg ha hb, by ring⟩

private theorem hp_values :
    (274 : ℝ) * 3 = 822 ∧ (822 : ℝ) / 274 = 3 ∧ (822 : ℝ) - 3 = 819 ∧ (3 : ℝ) ≤ 822 := by
  norm_num
private theorem hp_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 268 * (a + b) = 268 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hp_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1709 * x) / w = 1709 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelStagedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a + 20 * b ∧ b ≤ 20 * a + b ∧ 0 ≤ a * b ∧ (a + 20 * b) - 20 * b = a) ∧ ((274 : ℝ) * 3 = 822 ∧ (822 : ℝ) / 274 = 3 ∧ (822 : ℝ) - 3 = 819 ∧ (3 : ℝ) ≤ 822) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 268 * (a + b) = 268 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1709 * x) / w = 1709 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact @hp_staged a b ha hb
  · exact hp_values
  · intro a b n ha hb h; exact @hp_split a b n ha hb h
  · intro x w hw; exact @hp_scale x w hw
