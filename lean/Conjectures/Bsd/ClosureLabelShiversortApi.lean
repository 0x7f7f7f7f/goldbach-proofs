import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem dr_shiversort {a c : ℝ} (h : a ≤ c) :
    a ≤ (2 * a + 3 * c) / 5 ∧ (2 * a + 3 * c) / 5 ≤ c ∧ 0 ≤ c - a ∧ a ≤ c := by
  refine ⟨by linarith, by linarith, by linarith, h⟩

private theorem dr_values :
    (182 : ℝ) * 3 = 546 ∧ (546 : ℝ) / 182 = 3 ∧ (546 : ℝ) - 3 = 543 ∧ (3 : ℝ) ≤ 546 := by
  norm_num
private theorem dr_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 176 * (a + b) = 176 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem dr_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1039 * x) / w = 1039 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelShiversortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ (2 * a + 3 * c) / 5 ∧ (2 * a + 3 * c) / 5 ≤ c ∧ 0 ≤ c - a ∧ a ≤ c) ∧ ((182 : ℝ) * 3 = 546 ∧ (546 : ℝ) / 182 = 3 ∧ (546 : ℝ) - 3 = 543 ∧ (3 : ℝ) ≤ 546) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 176 * (a + b) = 176 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1039 * x) / w = 1039 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c h; exact @dr_shiversort a c h
  · exact dr_values
  · intro a b n ha hb h; exact @dr_split a b n ha hb h
  · intro x w hw; exact @dr_scale x w hw
