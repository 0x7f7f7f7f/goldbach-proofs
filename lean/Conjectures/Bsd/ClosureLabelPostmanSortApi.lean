import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem em_postman {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ a + 7 * b ∧ b ≤ 7 * a + b ∧ 0 ≤ a * b ∧ (a + 7 * b) - 7 * b = a := by
  refine ⟨by linarith, by linarith, mul_nonneg ha hb, by ring⟩

private theorem em_values :
    (196 : ℝ) * 3 = 588 ∧ (588 : ℝ) / 196 = 3 ∧ (588 : ℝ) - 3 = 585 ∧ (3 : ℝ) ≤ 588 := by
  norm_num
private theorem em_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 190 * (a + b) = 190 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem em_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1129 * x) / w = 1129 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelPostmanSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a + 7 * b ∧ b ≤ 7 * a + b ∧ 0 ≤ a * b ∧ (a + 7 * b) - 7 * b = a) ∧ ((196 : ℝ) * 3 = 588 ∧ (588 : ℝ) / 196 = 3 ∧ (588 : ℝ) - 3 = 585 ∧ (3 : ℝ) ≤ 588) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 190 * (a + b) = 190 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1129 * x) / w = 1129 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact @em_postman a b ha hb
  · exact em_values
  · intro a b n ha hb h; exact @em_split a b n ha hb h
  · intro x w hw; exact @em_scale x w hw
