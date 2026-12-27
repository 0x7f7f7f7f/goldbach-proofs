import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hw_beveled {a c : ℝ} (h : a ≤ c) :
    a ≤ c ∧ a ≤ (a + 46 * c) / 47 ∧ (a + 46 * c) / 47 ≤ c ∧ 0 ≤ c - a := by
  refine ⟨h, by linarith, by linarith, by linarith⟩

private theorem hw_values :
    (431 : ℝ) * 4 = 1724 ∧ (1724 : ℝ) / 431 = 4 ∧ (1724 : ℝ) - 4 = 1720 ∧ (4 : ℝ) ≤ 1724 := by
  norm_num
private theorem hw_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 425 * (a + b) = 425 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hw_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2927 * x) / w = 2927 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelBeveledMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ c ∧ a ≤ (a + 46 * c) / 47 ∧ (a + 46 * c) / 47 ≤ c ∧ 0 ≤ c - a) ∧ ((431 : ℝ) * 4 = 1724 ∧ (1724 : ℝ) / 431 = 4 ∧ (1724 : ℝ) - 4 = 1720 ∧ (4 : ℝ) ≤ 1724) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 425 * (a + b) = 425 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2927 * x) / w = 2927 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c h; exact @hw_beveled a c h
  · exact hw_values
  · intro a b n ha hb h; exact @hw_split a b n ha hb h
  · intro x w hw; exact @hw_scale x w hw
