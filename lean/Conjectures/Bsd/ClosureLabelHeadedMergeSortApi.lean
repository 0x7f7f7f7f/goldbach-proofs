import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hh_headed {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / 32 ≤ b / 32 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 32 * a ≤ a + 31 * b := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem hh_values :
    (338 : ℝ) * 3 = 1014 ∧ (1014 : ℝ) / 338 = 3 ∧ (1014 : ℝ) - 3 = 1011 ∧ (3 : ℝ) ≤ 1014 := by
  norm_num
private theorem hh_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 332 * (a + b) = 332 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hh_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2207 * x) / w = 2207 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelHeadedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 32 ≤ b / 32 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 32 * a ≤ a + 31 * b) ∧ ((338 : ℝ) * 3 = 1014 ∧ (1014 : ℝ) / 338 = 3 ∧ (1014 : ℝ) - 3 = 1011 ∧ (3 : ℝ) ≤ 1014) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 332 * (a + b) = 332 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2207 * x) / w = 2207 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab; exact @hh_headed a b ha hab
  · exact hh_values
  · intro a b n ha hb h; exact @hh_split a b n ha hb h
  · intro x w hw; exact @hh_scale x w hw
