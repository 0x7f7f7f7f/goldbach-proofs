import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hp_page {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / 27 ≤ b / 27 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 27 * a ≤ a + 26 * b := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem hp_values :
    (308 : ℝ) * 4 = 1232 ∧ (1232 : ℝ) / 308 = 4 ∧ (1232 : ℝ) - 4 = 1228 ∧ (4 : ℝ) ≤ 1232 := by
  norm_num
private theorem hp_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 302 * (a + b) = 302 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hp_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1993 * x) / w = 1993 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelPageMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 27 ≤ b / 27 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 27 * a ≤ a + 26 * b) ∧ ((308 : ℝ) * 4 = 1232 ∧ (1232 : ℝ) / 308 = 4 ∧ (1232 : ℝ) - 4 = 1228 ∧ (4 : ℝ) ≤ 1232) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 302 * (a + b) = 302 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1993 * x) / w = 1993 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab; exact @hp_page a b ha hab
  · exact hp_values
  · intro a b n ha hb h; exact @hp_split a b n ha hb h
  · intro x w hw; exact @hp_scale x w hw
