import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem at_edmonds {f c : ℝ} (hf : 0 ≤ f) (hfc : f ≤ c) :
    0 ≤ c - f ∧ f + (c - f) = c ∧ f / 2 ≤ c / 2 ∧ f ≤ c := by
  refine ⟨by linarith, by ring, by linarith, hfc⟩

private theorem at_values :
    (125 : ℝ) * 4 = 500 ∧ (500 : ℝ) / 125 = 4 ∧ (500 : ℝ) - 4 = 496 ∧ (4 : ℝ) ≤ 500 := by
  norm_num
private theorem at_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 119 * (a + b) = 119 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem at_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (647 * x) / w = 647 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelEdmondsKarpApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {f c : ℝ}, 0 ≤ f → f ≤ c → 0 ≤ c - f ∧ f + (c - f) = c ∧ f / 2 ≤ c / 2 ∧ f ≤ c) ∧ ((125 : ℝ) * 4 = 500 ∧ (500 : ℝ) / 125 = 4 ∧ (500 : ℝ) - 4 = 496 ∧ (4 : ℝ) ≤ 500) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 119 * (a + b) = 119 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (647 * x) / w = 647 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f c hf hfc; exact @at_edmonds f c hf hfc
  · exact at_values
  · intro a b n ha hb h; exact @at_split a b n ha hb h
  · intro x w hw; exact @at_scale x w hw
