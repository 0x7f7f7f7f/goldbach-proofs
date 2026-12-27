import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hr_blanked {d : ℝ} (hd : 0 ≤ d) (hdM : d ≤ 95) :
    d / 96 ≤ 1 ∧ 0 ≤ d / 96 ∧ d ≤ 96 ∧ 0 ≤ 95 - d := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem hr_values :
    (426 : ℝ) * 3 = 1278 ∧ (1278 : ℝ) / 426 = 3 ∧ (1278 : ℝ) - 3 = 1275 ∧ (3 : ℝ) ≤ 1278 := by
  norm_num
private theorem hr_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 420 * (a + b) = 420 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hr_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2887 * x) / w = 2887 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelBlankedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {d : ℝ}, 0 ≤ d → d ≤ 95 → d / 96 ≤ 1 ∧ 0 ≤ d / 96 ∧ d ≤ 96 ∧ 0 ≤ 95 - d) ∧ ((426 : ℝ) * 3 = 1278 ∧ (1278 : ℝ) / 426 = 3 ∧ (1278 : ℝ) - 3 = 1275 ∧ (3 : ℝ) ≤ 1278) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 420 * (a + b) = 420 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2887 * x) / w = 2887 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd hdM; exact @hr_blanked d hd hdM
  · exact hr_values
  · intro a b n ha hb h; exact @hr_split a b n ha hb h
  · intro x w hw; exact @hr_scale x w hw
