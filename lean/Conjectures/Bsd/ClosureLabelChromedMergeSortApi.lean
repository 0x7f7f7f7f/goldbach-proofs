import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hi_chromed {a c : ℝ} (h : a ≤ c) :
    a ≤ c ∧ a ≤ (a + 42 * c) / 43 ∧ (a + 42 * c) / 43 ≤ c ∧ 0 ≤ c - a := by
  refine ⟨h, by linarith, by linarith, by linarith⟩

private theorem hi_values :
    (407 : ℝ) * 4 = 1628 ∧ (1628 : ℝ) / 407 = 4 ∧ (1628 : ℝ) - 4 = 1624 ∧ (4 : ℝ) ≤ 1628 := by
  norm_num
private theorem hi_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 401 * (a + b) = 401 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hi_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2731 * x) / w = 2731 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelChromedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ c ∧ a ≤ (a + 42 * c) / 43 ∧ (a + 42 * c) / 43 ≤ c ∧ 0 ≤ c - a) ∧ ((407 : ℝ) * 4 = 1628 ∧ (1628 : ℝ) / 407 = 4 ∧ (1628 : ℝ) - 4 = 1624 ∧ (4 : ℝ) ≤ 1628) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 401 * (a + b) = 401 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2731 * x) / w = 2731 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c h; exact @hi_chromed a c h
  · exact hi_values
  · intro a b n ha hb h; exact @hi_split a b n ha hb h
  · intro x w hw; exact @hi_scale x w hw
