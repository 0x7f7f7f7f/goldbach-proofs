import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem ho_bored {a g : ℝ} (hg : 0 < g) :
    a ≤ a + g ∧ g / 50 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a := by
  refine ⟨by linarith, by linarith, mul_self_nonneg _, by ring⟩

private theorem ho_values :
    (445 : ℝ) * 4 = 1780 ∧ (1780 : ℝ) / 445 = 4 ∧ (1780 : ℝ) - 4 = 1776 ∧ (4 : ℝ) ≤ 1780 := by
  norm_num
private theorem ho_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 439 * (a + b) = 439 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem ho_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (3049 * x) / w = 3049 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelBoredMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a g : ℝ}, 0 < g → a ≤ a + g ∧ g / 50 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a) ∧ ((445 : ℝ) * 4 = 1780 ∧ (1780 : ℝ) / 445 = 4 ∧ (1780 : ℝ) - 4 = 1776 ∧ (4 : ℝ) ≤ 1780) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 439 * (a + b) = 439 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (3049 * x) / w = 3049 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a g hg; exact @ho_bored a g hg
  · exact ho_values
  · intro a b n ha hb h; exact @ho_split a b n ha hb h
  · intro x w hw; exact @ho_scale x w hw
