import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem cp_samplesort {a c : ℝ} (h : a ≤ c) :
    a ≤ c ∧ a ≤ (a + 2 * c) / 3 ∧ (a + 2 * c) / 3 ≤ c ∧ 0 ≤ c - a := by
  refine ⟨h, by linarith, by linarith, by linarith⟩

private theorem cp_values :
    (167 : ℝ) * 4 = 668 ∧ (668 : ℝ) / 167 = 4 ∧ (668 : ℝ) - 4 = 664 ∧ (4 : ℝ) ≤ 668 := by
  norm_num
private theorem cp_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 161 * (a + b) = 161 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem cp_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (941 * x) / w = 941 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelSamplesortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ c ∧ a ≤ (a + 2 * c) / 3 ∧ (a + 2 * c) / 3 ≤ c ∧ 0 ≤ c - a) ∧ ((167 : ℝ) * 4 = 668 ∧ (668 : ℝ) / 167 = 4 ∧ (668 : ℝ) - 4 = 664 ∧ (4 : ℝ) ≤ 668) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 161 * (a + b) = 161 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (941 * x) / w = 941 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c h; exact @cp_samplesort a c h
  · exact cp_values
  · intro a b n ha hb h; exact @cp_split a b n ha hb h
  · intro x w hw; exact @cp_scale x w hw
