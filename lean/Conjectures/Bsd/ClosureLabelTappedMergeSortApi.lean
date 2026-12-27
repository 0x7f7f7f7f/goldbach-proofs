import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hq_tapped {d : ℝ} (hd : 0 ≤ d) (hdM : d ≤ 87) :
    d / 88 ≤ 1 ∧ 0 ≤ d / 88 ∧ d ≤ 88 ∧ 0 ≤ 87 - d := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem hq_values :
    (402 : ℝ) * 3 = 1206 ∧ (1206 : ℝ) / 402 = 3 ∧ (1206 : ℝ) - 3 = 1203 ∧ (3 : ℝ) ≤ 1206 := by
  norm_num
private theorem hq_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 396 * (a + b) = 396 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hq_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2707 * x) / w = 2707 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelTappedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {d : ℝ}, 0 ≤ d → d ≤ 87 → d / 88 ≤ 1 ∧ 0 ≤ d / 88 ∧ d ≤ 88 ∧ 0 ≤ 87 - d) ∧ ((402 : ℝ) * 3 = 1206 ∧ (1206 : ℝ) / 402 = 3 ∧ (1206 : ℝ) - 3 = 1203 ∧ (3 : ℝ) ≤ 1206) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 396 * (a + b) = 396 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2707 * x) / w = 2707 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd hdM; exact @hq_tapped d hd hdM
  · exact hq_values
  · intro a b n ha hb h; exact @hq_split a b n ha hb h
  · intro x w hw; exact @hq_scale x w hw
