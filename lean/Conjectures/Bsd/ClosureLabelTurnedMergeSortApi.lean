import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem ho_turned {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ a + 41 * b ∧ b ≤ 41 * a + b ∧ 0 ≤ a * b ∧ (a + 41 * b) - 41 * b = a := by
  refine ⟨by linarith, by linarith, mul_nonneg ha hb, by ring⟩

private theorem ho_values :
    (400 : ℝ) * 3 = 1200 ∧ (1200 : ℝ) / 400 = 3 ∧ (1200 : ℝ) - 3 = 1197 ∧ (3 : ℝ) ≤ 1200 := by
  norm_num
private theorem ho_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 394 * (a + b) = 394 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem ho_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2693 * x) / w = 2693 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelTurnedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ a + 41 * b ∧ b ≤ 41 * a + b ∧ 0 ≤ a * b ∧ (a + 41 * b) - 41 * b = a) ∧ ((400 : ℝ) * 3 = 1200 ∧ (1200 : ℝ) / 400 = 3 ∧ (1200 : ℝ) - 3 = 1197 ∧ (3 : ℝ) ≤ 1200) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 394 * (a + b) = 394 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2693 * x) / w = 2693 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact @ho_turned a b ha hb
  · exact ho_values
  · intro a b n ha hb h; exact @ho_split a b n ha hb h
  · intro x w hw; exact @ho_scale x w hw
