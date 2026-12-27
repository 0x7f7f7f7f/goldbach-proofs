import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hr_regular {a c : ℝ} (h : a ≤ c) :
    a ≤ c ∧ a ≤ (a + 27 * c) / 28 ∧ (a + 27 * c) / 28 ≤ c ∧ 0 ≤ c - a := by
  refine ⟨h, by linarith, by linarith, by linarith⟩

private theorem hr_values :
    (317 : ℝ) * 3 = 951 ∧ (951 : ℝ) / 317 = 3 ∧ (951 : ℝ) - 3 = 948 ∧ (3 : ℝ) ≤ 951 := by
  norm_num
private theorem hr_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 311 * (a + b) = 311 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hr_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2053 * x) / w = 2053 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelRegularMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ c ∧ a ≤ (a + 27 * c) / 28 ∧ (a + 27 * c) / 28 ≤ c ∧ 0 ≤ c - a) ∧ ((317 : ℝ) * 3 = 951 ∧ (951 : ℝ) / 317 = 3 ∧ (951 : ℝ) - 3 = 948 ∧ (3 : ℝ) ≤ 951) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 311 * (a + b) = 311 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2053 * x) / w = 2053 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c h; exact @hr_regular a c h
  · exact hr_values
  · intro a b n ha hb h; exact @hr_split a b n ha hb h
  · intro x w hw; exact @hr_scale x w hw
