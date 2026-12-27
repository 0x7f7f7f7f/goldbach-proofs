import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem bj_flash {a c : ℝ} (h : a ≤ c) :
    a ≤ c ∧ a ≤ (a + c) / 2 ∧ (a + c) / 2 ≤ c ∧ 0 ≤ c - a := by
  refine ⟨h, by linarith, by linarith, by linarith⟩

private theorem bj_values :
    (149 : ℝ) * 4 = 596 ∧ (596 : ℝ) / 149 = 4 ∧ (596 : ℝ) - 4 = 592 ∧ (4 : ℝ) ≤ 596 := by
  norm_num
private theorem bj_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 143 * (a + b) = 143 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem bj_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (821 * x) / w = 821 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelFlashSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ c ∧ a ≤ (a + c) / 2 ∧ (a + c) / 2 ≤ c ∧ 0 ≤ c - a) ∧ ((149 : ℝ) * 4 = 596 ∧ (596 : ℝ) / 149 = 4 ∧ (596 : ℝ) - 4 = 592 ∧ (4 : ℝ) ≤ 596) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 143 * (a + b) = 143 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (821 * x) / w = 821 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c h; exact @bj_flash a c h
  · exact bj_values
  · intro a b n ha hb h; exact @bj_split a b n ha hb h
  · intro x w hw; exact @bj_scale x w hw
