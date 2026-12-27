import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem he_stack {d : ℝ} (hd : 0 ≤ d) (hdM : d ≤ 49) :
    d / 50 ≤ 1 ∧ 0 ≤ d / 50 ∧ d ≤ 50 ∧ 0 ≤ 49 - d := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem he_values :
    (288 : ℝ) * 3 = 864 ∧ (864 : ℝ) / 288 = 3 ∧ (864 : ℝ) - 3 = 861 ∧ (3 : ℝ) ≤ 864 := by
  norm_num
private theorem he_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 282 * (a + b) = 282 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem he_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1823 * x) / w = 1823 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelStackMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {d : ℝ}, 0 ≤ d → d ≤ 49 → d / 50 ≤ 1 ∧ 0 ≤ d / 50 ∧ d ≤ 50 ∧ 0 ≤ 49 - d) ∧ ((288 : ℝ) * 3 = 864 ∧ (864 : ℝ) / 288 = 3 ∧ (864 : ℝ) - 3 = 861 ∧ (3 : ℝ) ≤ 864) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 282 * (a + b) = 282 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1823 * x) / w = 1823 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd hdM; exact @he_stack d hd hdM
  · exact he_values
  · intro a b n ha hb h; exact @he_split a b n ha hb h
  · intro x w hw; exact @he_scale x w hw
