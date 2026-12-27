import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem ho_sparse {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / 28 ≤ b / 28 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 28 * a ≤ a + 27 * b := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem ho_values :
    (314 : ℝ) * 4 = 1256 ∧ (1256 : ℝ) / 314 = 4 ∧ (1256 : ℝ) - 4 = 1252 ∧ (4 : ℝ) ≤ 1256 := by
  norm_num
private theorem ho_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 308 * (a + b) = 308 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem ho_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2027 * x) / w = 2027 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelSparseMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 28 ≤ b / 28 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 28 * a ≤ a + 27 * b) ∧ ((314 : ℝ) * 4 = 1256 ∧ (1256 : ℝ) / 314 = 4 ∧ (1256 : ℝ) - 4 = 1252 ∧ (4 : ℝ) ≤ 1256) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 308 * (a + b) = 308 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2027 * x) / w = 2027 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab; exact @ho_sparse a b ha hab
  · exact ho_values
  · intro a b n ha hb h; exact @ho_split a b n ha hb h
  · intro x w hw; exact @ho_scale x w hw
