import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem eq_strand {a c : ℝ} (h : a ≤ c) :
    a ≤ c ∧ a ≤ (a + 13 * c) / 14 ∧ (a + 13 * c) / 14 ≤ c ∧ 0 ≤ c - a := by
  refine ⟨h, by linarith, by linarith, by linarith⟩

private theorem eq_values :
    (233 : ℝ) * 4 = 932 ∧ (932 : ℝ) / 233 = 4 ∧ (932 : ℝ) - 4 = 928 ∧ (4 : ℝ) ≤ 932 := by
  norm_num
private theorem eq_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 227 * (a + b) = 227 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem eq_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1429 * x) / w = 1429 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelStrandMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ c ∧ a ≤ (a + 13 * c) / 14 ∧ (a + 13 * c) / 14 ≤ c ∧ 0 ≤ c - a) ∧ ((233 : ℝ) * 4 = 932 ∧ (932 : ℝ) / 233 = 4 ∧ (932 : ℝ) - 4 = 928 ∧ (4 : ℝ) ≤ 932) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 227 * (a + b) = 227 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1429 * x) / w = 1429 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c h; exact @eq_strand a c h
  · exact eq_values
  · intro a b n ha hb h; exact @eq_split a b n ha hb h
  · intro x w hw; exact @eq_scale x w hw
