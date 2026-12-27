import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem ef_bottom {d : ℝ} (hd : 0 ≤ d) (hdM : d ≤ 27) :
    d / 28 ≤ 1 ∧ 0 ≤ d / 28 ∧ d ≤ 28 ∧ 0 ≤ 27 - d := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem ef_values :
    (222 : ℝ) * 3 = 666 ∧ (666 : ℝ) / 222 = 3 ∧ (666 : ℝ) - 3 = 663 ∧ (3 : ℝ) ≤ 666 := by
  norm_num
private theorem ef_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 216 * (a + b) = 216 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem ef_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1319 * x) / w = 1319 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelBottomUpMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {d : ℝ}, 0 ≤ d → d ≤ 27 → d / 28 ≤ 1 ∧ 0 ≤ d / 28 ∧ d ≤ 28 ∧ 0 ≤ 27 - d) ∧ ((222 : ℝ) * 3 = 666 ∧ (666 : ℝ) / 222 = 3 ∧ (666 : ℝ) - 3 = 663 ∧ (3 : ℝ) ≤ 666) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 216 * (a + b) = 216 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1319 * x) / w = 1319 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd hdM; exact @ef_bottom d hd hdM
  · exact ef_values
  · intro a b n ha hb h; exact @ef_split a b n ha hb h
  · intro x w hw; exact @ef_scale x w hw
