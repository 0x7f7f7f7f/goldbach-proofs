import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem em_eager {a g : ℝ} (hg : 0 < g) :
    a ≤ a + g ∧ g / 14 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a := by
  refine ⟨by linarith, by linarith, mul_self_nonneg _, by ring⟩

private theorem em_values :
    (229 : ℝ) * 4 = 916 ∧ (916 : ℝ) / 229 = 4 ∧ (916 : ℝ) - 4 = 912 ∧ (4 : ℝ) ≤ 916 := by
  norm_num
private theorem em_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 223 * (a + b) = 223 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem em_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1399 * x) / w = 1399 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelEagerMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a g : ℝ}, 0 < g → a ≤ a + g ∧ g / 14 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a) ∧ ((229 : ℝ) * 4 = 916 ∧ (916 : ℝ) / 229 = 4 ∧ (916 : ℝ) - 4 = 912 ∧ (4 : ℝ) ≤ 916) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 223 * (a + b) = 223 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1399 * x) / w = 1399 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a g hg; exact @em_eager a g hg
  · exact em_values
  · intro a b n ha hb h; exact @em_split a b n ha hb h
  · intro x w hw; exact @em_scale x w hw
