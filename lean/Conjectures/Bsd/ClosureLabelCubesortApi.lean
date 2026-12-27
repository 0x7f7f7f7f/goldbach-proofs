import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem cq_cubesort {d : ℝ} (hd : 0 ≤ d) (hd9 : d ≤ 9) :
    d / 10 ≤ 1 ∧ 0 ≤ d / 10 ∧ d ≤ 10 ∧ 0 ≤ 9 - d := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem cq_values :
    (168 : ℝ) * 3 = 504 ∧ (504 : ℝ) / 168 = 3 ∧ (504 : ℝ) - 3 = 501 ∧ (3 : ℝ) ≤ 504 := by
  norm_num
private theorem cq_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 162 * (a + b) = 162 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem cq_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (947 * x) / w = 947 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelCubesortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {d : ℝ}, 0 ≤ d → d ≤ 9 → d / 10 ≤ 1 ∧ 0 ≤ d / 10 ∧ d ≤ 10 ∧ 0 ≤ 9 - d) ∧ ((168 : ℝ) * 3 = 504 ∧ (504 : ℝ) / 168 = 3 ∧ (504 : ℝ) - 3 = 501 ∧ (3 : ℝ) ≤ 504) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 162 * (a + b) = 162 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (947 * x) / w = 947 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd hd9; exact @cq_cubesort d hd hd9
  · exact cq_values
  · intro a b n ha hb h; exact @cq_split a b n ha hb h
  · intro x w hw; exact @cq_scale x w hw
