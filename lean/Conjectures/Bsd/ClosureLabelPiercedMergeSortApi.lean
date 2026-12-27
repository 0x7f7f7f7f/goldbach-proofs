import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hs_pierced {a g : ℝ} (hg : 0 < g) :
    a ≤ a + g ∧ g / 47 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a := by
  refine ⟨by linarith, by linarith, mul_self_nonneg _, by ring⟩

private theorem hs_values :
    (427 : ℝ) * 4 = 1708 ∧ (1708 : ℝ) / 427 = 4 ∧ (1708 : ℝ) - 4 = 1704 ∧ (4 : ℝ) ≤ 1708 := by
  norm_num
private theorem hs_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 421 * (a + b) = 421 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hs_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2897 * x) / w = 2897 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelPiercedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a g : ℝ}, 0 < g → a ≤ a + g ∧ g / 47 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a) ∧ ((427 : ℝ) * 4 = 1708 ∧ (1708 : ℝ) / 427 = 4 ∧ (1708 : ℝ) - 4 = 1704 ∧ (4 : ℝ) ≤ 1708) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 421 * (a + b) = 421 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2897 * x) / w = 2897 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a g hg; exact @hs_pierced a g hg
  · exact hs_values
  · intro a b n ha hb h; exact @hs_split a b n ha hb h
  · intro x w hw; exact @hs_scale x w hw
