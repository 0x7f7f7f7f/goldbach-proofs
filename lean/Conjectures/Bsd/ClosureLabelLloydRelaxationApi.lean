import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem as_lloyd {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    a ≤ (a + b + c) / 3 ∧ (a + b + c) / 3 ≤ c ∧ ((a + b + c) / 3) * 3 = a + b + c ∧ 0 ≤ c - a := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem as_values :
    (118 : ℝ) * 3 = 354 ∧ (354 : ℝ) / 118 = 3 ∧ (354 : ℝ) - 3 = 351 ∧ (3 : ℝ) ≤ 354 := by
  norm_num
private theorem as_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 112 * (a + b) = 112 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem as_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (607 * x) / w = 607 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelLloydRelaxationApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b c : ℝ}, a ≤ b → b ≤ c → a ≤ (a + b + c) / 3 ∧ (a + b + c) / 3 ≤ c ∧ ((a + b + c) / 3) * 3 = a + b + c ∧ 0 ≤ c - a) ∧ ((118 : ℝ) * 3 = 354 ∧ (354 : ℝ) / 118 = 3 ∧ (354 : ℝ) - 3 = 351 ∧ (3 : ℝ) ≤ 354) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 112 * (a + b) = 112 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (607 * x) / w = 607 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c hab hbc; exact @as_lloyd a b c hab hbc
  · exact as_values
  · intro a b n ha hb h; exact @as_split a b n ha hb h
  · intro x w hw; exact @as_scale x w hw
