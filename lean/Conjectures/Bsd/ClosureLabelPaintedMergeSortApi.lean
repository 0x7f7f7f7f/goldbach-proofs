import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hm_painted {a c : ℝ} (h : a ≤ c) :
    a ≤ c ∧ a ≤ (a + 33 * c) / 34 ∧ (a + 33 * c) / 34 ≤ c ∧ 0 ≤ c - a := by
  refine ⟨h, by linarith, by linarith, by linarith⟩

private theorem hm_values :
    (353 : ℝ) * 4 = 1412 ∧ (1412 : ℝ) / 353 = 4 ∧ (1412 : ℝ) - 4 = 1408 ∧ (4 : ℝ) ≤ 1412 := by
  norm_num
private theorem hm_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 347 * (a + b) = 347 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hm_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2311 * x) / w = 2311 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelPaintedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ c ∧ a ≤ (a + 33 * c) / 34 ∧ (a + 33 * c) / 34 ≤ c ∧ 0 ≤ c - a) ∧ ((353 : ℝ) * 4 = 1412 ∧ (1412 : ℝ) / 353 = 4 ∧ (1412 : ℝ) - 4 = 1408 ∧ (4 : ℝ) ≤ 1412) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 347 * (a + b) = 347 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2311 * x) / w = 2311 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c h; exact @hm_painted a c h
  · exact hm_values
  · intro a b n ha hb h; exact @hm_split a b n ha hb h
  · intro x w hw; exact @hm_scale x w hw
