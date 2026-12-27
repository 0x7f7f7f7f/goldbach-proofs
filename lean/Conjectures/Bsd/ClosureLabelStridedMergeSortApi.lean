import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hj_strided {a c : ℝ} (h : a ≤ c) :
    a ≤ c ∧ a ≤ (a + 23 * c) / 24 ∧ (a + 23 * c) / 24 ≤ c ∧ 0 ≤ c - a := by
  refine ⟨h, by linarith, by linarith, by linarith⟩

private theorem hj_values :
    (293 : ℝ) * 4 = 1172 ∧ (1172 : ℝ) / 293 = 4 ∧ (1172 : ℝ) - 4 = 1168 ∧ (4 : ℝ) ≤ 1172 := by
  norm_num
private theorem hj_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 287 * (a + b) = 287 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hj_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1871 * x) / w = 1871 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelStridedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ c ∧ a ≤ (a + 23 * c) / 24 ∧ (a + 23 * c) / 24 ≤ c ∧ 0 ≤ c - a) ∧ ((293 : ℝ) * 4 = 1172 ∧ (1172 : ℝ) / 293 = 4 ∧ (1172 : ℝ) - 4 = 1168 ∧ (4 : ℝ) ≤ 1172) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 287 * (a + b) = 287 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1871 * x) / w = 1871 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c h; exact @hj_strided a c h
  · exact hj_values
  · intro a b n ha hb h; exact @hj_split a b n ha hb h
  · intro x w hw; exact @hj_scale x w hw
