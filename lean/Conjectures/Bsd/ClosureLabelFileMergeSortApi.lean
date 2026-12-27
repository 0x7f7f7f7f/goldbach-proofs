import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem fm_file {a c : ℝ} (h : a ≤ c) :
    a ≤ c ∧ a ≤ (a + 15 * c) / 16 ∧ (a + 15 * c) / 16 ≤ c ∧ 0 ≤ c - a := by
  refine ⟨h, by linarith, by linarith, by linarith⟩

private theorem fm_values :
    (245 : ℝ) * 4 = 980 ∧ (980 : ℝ) / 245 = 4 ∧ (980 : ℝ) - 4 = 976 ∧ (4 : ℝ) ≤ 980 := by
  norm_num
private theorem fm_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 239 * (a + b) = 239 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem fm_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1493 * x) / w = 1493 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelFileMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ c ∧ a ≤ (a + 15 * c) / 16 ∧ (a + 15 * c) / 16 ≤ c ∧ 0 ≤ c - a) ∧ ((245 : ℝ) * 4 = 980 ∧ (980 : ℝ) / 245 = 4 ∧ (980 : ℝ) - 4 = 976 ∧ (4 : ℝ) ≤ 980) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 239 * (a + b) = 239 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1493 * x) / w = 1493 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c h; exact @fm_file a c h
  · exact fm_values
  · intro a b n ha hb h; exact @fm_split a b n ha hb h
  · intro x w hw; exact @fm_scale x w hw
