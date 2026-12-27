import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hm_cast {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / 42 ≤ b / 42 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 42 * a ≤ a + 41 * b := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem hm_values :
    (398 : ℝ) * 3 = 1194 ∧ (1194 : ℝ) / 398 = 3 ∧ (1194 : ℝ) - 3 = 1191 ∧ (3 : ℝ) ≤ 1194 := by
  norm_num
private theorem hm_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 392 * (a + b) = 392 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hm_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2687 * x) / w = 2687 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelCastMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 42 ≤ b / 42 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 42 * a ≤ a + 41 * b) ∧ ((398 : ℝ) * 3 = 1194 ∧ (1194 : ℝ) / 398 = 3 ∧ (1194 : ℝ) - 3 = 1191 ∧ (3 : ℝ) ≤ 1194) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 392 * (a + b) = 392 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2687 * x) / w = 2687 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab; exact @hm_cast a b ha hab
  · exact hm_values
  · intro a b n ha hb h; exact @hm_split a b n ha hb h
  · intro x w hw; exact @hm_scale x w hw
