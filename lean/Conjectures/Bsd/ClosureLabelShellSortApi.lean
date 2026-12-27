import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem ap_shell {a g : ℝ} (hg : 0 < g) :
    a ≤ a + g ∧ (a + g) - g = a ∧ g / 2 ≤ g ∧ 0 ≤ g * g := by
  refine ⟨by linarith, by ring, by linarith, mul_self_nonneg _⟩

private theorem ap_values :
    (130 : ℝ) * 3 = 390 ∧ (390 : ℝ) / 130 = 3 ∧ (390 : ℝ) - 3 = 387 ∧ (3 : ℝ) ≤ 390 := by
  norm_num
private theorem ap_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 124 * (a + b) = 124 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem ap_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (677 * x) / w = 677 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelShellSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a g : ℝ}, 0 < g → a ≤ a + g ∧ (a + g) - g = a ∧ g / 2 ≤ g ∧ 0 ≤ g * g) ∧ ((130 : ℝ) * 3 = 390 ∧ (390 : ℝ) / 130 = 3 ∧ (390 : ℝ) - 3 = 387 ∧ (3 : ℝ) ≤ 390) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 124 * (a + b) = 124 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (677 * x) / w = 677 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a g hg; exact @ap_shell a g hg
  · exact ap_values
  · intro a b n ha hb h; exact @ap_split a b n ha hb h
  · intro x w hw; exact @ap_scale x w hw
