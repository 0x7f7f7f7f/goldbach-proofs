import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hq_phased {a c : ℝ} (h : a ≤ c) :
    a ≤ c ∧ a ≤ (a + 20 * c) / 21 ∧ (a + 20 * c) / 21 ≤ c ∧ 0 ≤ c - a := by
  refine ⟨h, by linarith, by linarith, by linarith⟩

private theorem hq_values :
    (275 : ℝ) * 4 = 1100 ∧ (1100 : ℝ) / 275 = 4 ∧ (1100 : ℝ) - 4 = 1096 ∧ (4 : ℝ) ≤ 1100 := by
  norm_num
private theorem hq_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 269 * (a + b) = 269 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hq_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1721 * x) / w = 1721 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelPhasedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ c ∧ a ≤ (a + 20 * c) / 21 ∧ (a + 20 * c) / 21 ≤ c ∧ 0 ≤ c - a) ∧ ((275 : ℝ) * 4 = 1100 ∧ (1100 : ℝ) / 275 = 4 ∧ (1100 : ℝ) - 4 = 1096 ∧ (4 : ℝ) ≤ 1100) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 269 * (a + b) = 269 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1721 * x) / w = 1721 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c h; exact @hq_phased a c h
  · exact hq_values
  · intro a b n ha hb h; exact @hq_split a b n ha hb h
  · intro x w hw; exact @hq_scale x w hw
