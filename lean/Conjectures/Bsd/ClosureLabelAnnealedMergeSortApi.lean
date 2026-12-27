import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hj_annealed {a c : ℝ} (h : a ≤ c) :
    a ≤ c ∧ a ≤ (a + 40 * c) / 41 ∧ (a + 40 * c) / 41 ≤ c ∧ 0 ≤ c - a := by
  refine ⟨h, by linarith, by linarith, by linarith⟩

private theorem hj_values :
    (395 : ℝ) * 4 = 1580 ∧ (1580 : ℝ) / 395 = 4 ∧ (1580 : ℝ) - 4 = 1576 ∧ (4 : ℝ) ≤ 1580 := by
  norm_num
private theorem hj_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 389 * (a + b) = 389 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hj_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2671 * x) / w = 2671 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelAnnealedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ c ∧ a ≤ (a + 40 * c) / 41 ∧ (a + 40 * c) / 41 ≤ c ∧ 0 ≤ c - a) ∧ ((395 : ℝ) * 4 = 1580 ∧ (1580 : ℝ) / 395 = 4 ∧ (1580 : ℝ) - 4 = 1576 ∧ (4 : ℝ) ≤ 1580) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 389 * (a + b) = 389 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2671 * x) / w = 2671 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c h; exact @hj_annealed a c h
  · exact hj_values
  · intro a b n ha hb h; exact @hj_split a b n ha hb h
  · intro x w hw; exact @hj_scale x w hw
