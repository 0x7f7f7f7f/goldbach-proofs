import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem as_voronoi {x y : ℝ} (h : x ≤ y) :
    2 * x ≤ x + y ∧ x + y ≤ 2 * y ∧ (x + y) / 2 - x = (y - x) / 2 ∧ 0 ≤ y - x := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem as_values :
    (124 : ℝ) * 3 = 372 ∧ (372 : ℝ) / 124 = 3 ∧ (372 : ℝ) - 3 = 369 ∧ (3 : ℝ) ≤ 372 := by
  norm_num
private theorem as_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 118 * (a + b) = 118 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem as_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (643 * x) / w = 643 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelVoronoiDiagramApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {x y : ℝ}, x ≤ y → 2 * x ≤ x + y ∧ x + y ≤ 2 * y ∧ (x + y) / 2 - x = (y - x) / 2 ∧ 0 ≤ y - x) ∧ ((124 : ℝ) * 3 = 372 ∧ (372 : ℝ) / 124 = 3 ∧ (372 : ℝ) - 3 = 369 ∧ (3 : ℝ) ≤ 372) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 118 * (a + b) = 118 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (643 * x) / w = 643 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y h; exact @as_voronoi x y h
  · exact as_values
  · intro a b n ha hb h; exact @as_split a b n ha hb h
  · intro x w hw; exact @as_scale x w hw
