import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem ao_comb {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ a + b ∧ b ≤ a + b ∧ (a + b) - b = a ∧ 0 ≤ a * b := by
  refine ⟨by linarith, by linarith, by ring, mul_nonneg ha hb⟩

private theorem ao_values :
    (142 : ℝ) * 3 = 426 ∧ (426 : ℝ) / 142 = 3 ∧ (426 : ℝ) - 3 = 423 ∧ (3 : ℝ) ≤ 426 := by
  norm_num
private theorem ao_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 136 * (a + b) = 136 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem ao_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (761 * x) / w = 761 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelCombSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a + b ∧ b ≤ a + b ∧ (a + b) - b = a ∧ 0 ≤ a * b) ∧ ((142 : ℝ) * 3 = 426 ∧ (426 : ℝ) / 142 = 3 ∧ (426 : ℝ) - 3 = 423 ∧ (3 : ℝ) ≤ 426) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 136 * (a + b) = 136 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (761 * x) / w = 761 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact @ao_comb a b ha hb
  · exact ao_values
  · intro a b n ha hb h; exact @ao_split a b n ha hb h
  · intro x w hw; exact @ao_scale x w hw
