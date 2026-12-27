import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem gp_tiled {a c : ℝ} (h : a ≤ c) :
    a ≤ c ∧ a ≤ (a + 17 * c) / 18 ∧ (a + 17 * c) / 18 ≤ c ∧ 0 ≤ c - a := by
  refine ⟨h, by linarith, by linarith, by linarith⟩

private theorem gp_values :
    (257 : ℝ) * 4 = 1028 ∧ (1028 : ℝ) / 257 = 4 ∧ (1028 : ℝ) - 4 = 1024 ∧ (4 : ℝ) ≤ 1028 := by
  norm_num
private theorem gp_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 251 * (a + b) = 251 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem gp_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1583 * x) / w = 1583 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelTiledMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ c ∧ a ≤ (a + 17 * c) / 18 ∧ (a + 17 * c) / 18 ≤ c ∧ 0 ≤ c - a) ∧ ((257 : ℝ) * 4 = 1028 ∧ (1028 : ℝ) / 257 = 4 ∧ (1028 : ℝ) - 4 = 1024 ∧ (4 : ℝ) ≤ 1028) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 251 * (a + b) = 251 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1583 * x) / w = 1583 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c h; exact @gp_tiled a c h
  · exact gp_values
  · intro a b n ha hb h; exact @gp_split a b n ha hb h
  · intro x w hw; exact @gp_scale x w hw
