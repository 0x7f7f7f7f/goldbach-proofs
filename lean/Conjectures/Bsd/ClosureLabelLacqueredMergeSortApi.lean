import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hp_lacquered {d : ℝ} (hd : 0 ≤ d) (hdM : d ≤ 79) :
    d / 80 ≤ 1 ∧ 0 ≤ d / 80 ∧ d ≤ 80 ∧ 0 ≤ 79 - d := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem hp_values :
    (378 : ℝ) * 3 = 1134 ∧ (1134 : ℝ) / 378 = 3 ∧ (1134 : ℝ) - 3 = 1131 ∧ (3 : ℝ) ≤ 1134 := by
  norm_num
private theorem hp_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 372 * (a + b) = 372 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hp_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2521 * x) / w = 2521 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelLacqueredMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {d : ℝ}, 0 ≤ d → d ≤ 79 → d / 80 ≤ 1 ∧ 0 ≤ d / 80 ∧ d ≤ 80 ∧ 0 ≤ 79 - d) ∧ ((378 : ℝ) * 3 = 1134 ∧ (1134 : ℝ) / 378 = 3 ∧ (1134 : ℝ) - 3 = 1131 ∧ (3 : ℝ) ≤ 1134) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 372 * (a + b) = 372 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2521 * x) / w = 2521 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd hdM; exact @hp_lacquered d hd hdM
  · exact hp_values
  · intro a b n ha hb h; exact @hp_split a b n ha hb h
  · intro x w hw; exact @hp_scale x w hw
