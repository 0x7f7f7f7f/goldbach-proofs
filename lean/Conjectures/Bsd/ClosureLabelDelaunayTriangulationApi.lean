import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem ar_delaunay {r d : ℝ} (hd : 0 ≤ d) (hdr : d ≤ r) :
    d * d ≤ r * r ∧ 0 ≤ r - d ∧ (r - d) + d = r ∧ d / 2 ≤ r / 2 := by
  have h1 : d * d ≤ r * r := by nlinarith [mul_nonneg (sub_nonneg.mpr hdr) (show (0:ℝ) ≤ r + d by linarith)]
  refine ⟨h1, by linarith, by ring, by linarith⟩

private theorem ar_values :
    (123 : ℝ) * 4 = 492 ∧ (492 : ℝ) / 123 = 4 ∧ (492 : ℝ) - 4 = 488 ∧ (4 : ℝ) ≤ 492 := by
  norm_num
private theorem ar_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 117 * (a + b) = 117 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem ar_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (641 * x) / w = 641 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelDelaunayTriangulationApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {r d : ℝ}, 0 ≤ d → d ≤ r → d * d ≤ r * r ∧ 0 ≤ r - d ∧ (r - d) + d = r ∧ d / 2 ≤ r / 2) ∧ ((123 : ℝ) * 4 = 492 ∧ (492 : ℝ) / 123 = 4 ∧ (492 : ℝ) - 4 = 488 ∧ (4 : ℝ) ≤ 492) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 117 * (a + b) = 117 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (641 * x) / w = 641 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r d hd hdr; exact @ar_delaunay r d hd hdr
  · exact ar_values
  · intro a b n ha hb h; exact @ar_split a b n ha hb h
  · intro x w hw; exact @ar_scale x w hw
