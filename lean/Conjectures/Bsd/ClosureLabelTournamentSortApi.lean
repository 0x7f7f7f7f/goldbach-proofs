import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem bl_tournament {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ≤ b ∧ a + b ≤ 2 * b ∧ 0 ≤ b - a ∧ (a + b) / 2 ≤ b := by
  refine ⟨hab, by linarith, by linarith, by linarith⟩

private theorem bl_values :
    (151 : ℝ) * 4 = 604 ∧ (604 : ℝ) / 151 = 4 ∧ (604 : ℝ) - 4 = 600 ∧ (4 : ℝ) ≤ 604 := by
  norm_num
private theorem bl_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 145 * (a + b) = 145 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem bl_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (827 * x) / w = 827 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelTournamentSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a ≤ b ∧ a + b ≤ 2 * b ∧ 0 ≤ b - a ∧ (a + b) / 2 ≤ b) ∧ ((151 : ℝ) * 4 = 604 ∧ (604 : ℝ) / 151 = 4 ∧ (604 : ℝ) - 4 = 600 ∧ (4 : ℝ) ≤ 604) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 145 * (a + b) = 145 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (827 * x) / w = 827 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab; exact @bl_tournament a b ha hab
  · exact bl_values
  · intro a b n ha hb h; exact @bl_split a b n ha hb h
  · intro x w hw; exact @bl_scale x w hw
