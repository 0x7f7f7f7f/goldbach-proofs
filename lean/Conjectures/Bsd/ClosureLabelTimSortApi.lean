import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem aq_tim {a c : ℝ} (h : a ≤ c) :
    a ≤ c ∧ a ≤ (a + c) / 2 ∧ (a + c) / 2 ≤ c ∧ 0 ≤ c - a := by
  refine ⟨h, by linarith, by linarith, by linarith⟩

private theorem aq_values :
    (131 : ℝ) * 4 = 524 ∧ (524 : ℝ) / 131 = 4 ∧ (524 : ℝ) - 4 = 520 ∧ (4 : ℝ) ≤ 524 := by
  norm_num
private theorem aq_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 125 * (a + b) = 125 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem aq_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (683 * x) / w = 683 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelTimSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ c ∧ a ≤ (a + c) / 2 ∧ (a + c) / 2 ≤ c ∧ 0 ≤ c - a) ∧ ((131 : ℝ) * 4 = 524 ∧ (524 : ℝ) / 131 = 4 ∧ (524 : ℝ) - 4 = 520 ∧ (4 : ℝ) ≤ 524) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 125 * (a + b) = 125 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (683 * x) / w = 683 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c h; exact @aq_tim a c h
  · exact aq_values
  · intro a b n ha hb h; exact @aq_split a b n ha hb h
  · intro x w hw; exact @aq_scale x w hw
