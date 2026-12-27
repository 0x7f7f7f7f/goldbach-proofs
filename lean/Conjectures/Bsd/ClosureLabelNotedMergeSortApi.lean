import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hq_noted {a c : ℝ} (h : a ≤ c) :
    a ≤ c ∧ a ≤ (a + 32 * c) / 33 ∧ (a + 32 * c) / 33 ≤ c ∧ 0 ≤ c - a := by
  refine ⟨h, by linarith, by linarith, by linarith⟩

private theorem hq_values :
    (347 : ℝ) * 4 = 1388 ∧ (1388 : ℝ) / 347 = 4 ∧ (1388 : ℝ) - 4 = 1384 ∧ (4 : ℝ) ≤ 1388 := by
  norm_num
private theorem hq_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 341 * (a + b) = 341 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hq_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2273 * x) / w = 2273 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelNotedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ c ∧ a ≤ (a + 32 * c) / 33 ∧ (a + 32 * c) / 33 ≤ c ∧ 0 ≤ c - a) ∧ ((347 : ℝ) * 4 = 1388 ∧ (1388 : ℝ) / 347 = 4 ∧ (1388 : ℝ) - 4 = 1384 ∧ (4 : ℝ) ≤ 1388) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 341 * (a + b) = 341 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2273 * x) / w = 2273 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c h; exact @hq_noted a c h
  · exact hq_values
  · intro a b n ha hb h; exact @hq_split a b n ha hb h
  · intro x w hw; exact @hq_scale x w hw
