import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hj_nickeled {d : ℝ} (hd : 0 ≤ d) (hdM : d ≤ 89) :
    d / 90 ≤ 1 ∧ 0 ≤ d / 90 ∧ d ≤ 90 ∧ 0 ≤ 89 - d := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem hj_values :
    (408 : ℝ) * 3 = 1224 ∧ (1224 : ℝ) / 408 = 3 ∧ (1224 : ℝ) - 3 = 1221 ∧ (3 : ℝ) ≤ 1224 := by
  norm_num
private theorem hj_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 402 * (a + b) = 402 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hj_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2741 * x) / w = 2741 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelNickeledMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {d : ℝ}, 0 ≤ d → d ≤ 89 → d / 90 ≤ 1 ∧ 0 ≤ d / 90 ∧ d ≤ 90 ∧ 0 ≤ 89 - d) ∧ ((408 : ℝ) * 3 = 1224 ∧ (1224 : ℝ) / 408 = 3 ∧ (1224 : ℝ) - 3 = 1221 ∧ (3 : ℝ) ≤ 1224) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 402 * (a + b) = 402 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2741 * x) / w = 2741 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd hdM; exact @hj_nickeled d hd hdM
  · exact hj_values
  · intro a b n ha hb h; exact @hj_split a b n ha hb h
  · intro x w hw; exact @hj_scale x w hw
