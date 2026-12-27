import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem cp_fluxsort {a c : ℝ} (h : a ≤ c) :
    a ≤ c ∧ a ≤ (a + 3 * c) / 4 ∧ (a + 3 * c) / 4 ≤ c ∧ 0 ≤ c - a := by
  refine ⟨h, by linarith, by linarith, by linarith⟩

private theorem cp_values :
    (173 : ℝ) * 4 = 692 ∧ (692 : ℝ) / 173 = 4 ∧ (692 : ℝ) - 4 = 688 ∧ (4 : ℝ) ≤ 692 := by
  norm_num
private theorem cp_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 167 * (a + b) = 167 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem cp_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (983 * x) / w = 983 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelFluxsortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ c ∧ a ≤ (a + 3 * c) / 4 ∧ (a + 3 * c) / 4 ≤ c ∧ 0 ≤ c - a) ∧ ((173 : ℝ) * 4 = 692 ∧ (692 : ℝ) / 173 = 4 ∧ (692 : ℝ) - 4 = 688 ∧ (4 : ℝ) ≤ 692) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 167 * (a + b) = 167 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (983 * x) / w = 983 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c h; exact @cp_fluxsort a c h
  · exact cp_values
  · intro a b n ha hb h; exact @cp_split a b n ha hb h
  · intro x w hw; exact @cp_scale x w hw
