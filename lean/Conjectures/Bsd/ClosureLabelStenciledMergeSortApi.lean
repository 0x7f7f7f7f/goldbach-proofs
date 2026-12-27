import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hk_stenciled {d : ℝ} (hd : 0 ≤ d) (hdM : d ≤ 73) :
    d / 74 ≤ 1 ∧ 0 ≤ d / 74 ∧ d ≤ 74 ∧ 0 ≤ 73 - d := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem hk_values :
    (360 : ℝ) * 3 = 1080 ∧ (1080 : ℝ) / 360 = 3 ∧ (1080 : ℝ) - 3 = 1077 ∧ (3 : ℝ) ≤ 1080 := by
  norm_num
private theorem hk_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 354 * (a + b) = 354 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hk_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2371 * x) / w = 2371 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelStenciledMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {d : ℝ}, 0 ≤ d → d ≤ 73 → d / 74 ≤ 1 ∧ 0 ≤ d / 74 ∧ d ≤ 74 ∧ 0 ≤ 73 - d) ∧ ((360 : ℝ) * 3 = 1080 ∧ (1080 : ℝ) / 360 = 3 ∧ (1080 : ℝ) - 3 = 1077 ∧ (3 : ℝ) ≤ 1080) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 354 * (a + b) = 354 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2371 * x) / w = 2371 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd hdM; exact @hk_stenciled d hd hdM
  · exact hk_values
  · intro a b n ha hb h; exact @hk_split a b n ha hb h
  · intro x w hw; exact @hk_scale x w hw
