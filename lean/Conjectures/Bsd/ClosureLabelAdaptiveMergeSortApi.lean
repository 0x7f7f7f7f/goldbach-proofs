import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem ek_adaptive {a c : ℝ} (h : a ≤ c) :
    a ≤ c ∧ a ≤ (a + 12 * c) / 13 ∧ (a + 12 * c) / 13 ≤ c ∧ 0 ≤ c - a := by
  refine ⟨h, by linarith, by linarith, by linarith⟩

private theorem ek_values :
    (227 : ℝ) * 4 = 908 ∧ (908 : ℝ) / 227 = 4 ∧ (908 : ℝ) - 4 = 904 ∧ (4 : ℝ) ≤ 908 := by
  norm_num
private theorem ek_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 221 * (a + b) = 221 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem ek_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1373 * x) / w = 1373 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelAdaptiveMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ c ∧ a ≤ (a + 12 * c) / 13 ∧ (a + 12 * c) / 13 ≤ c ∧ 0 ≤ c - a) ∧ ((227 : ℝ) * 4 = 908 ∧ (908 : ℝ) / 227 = 4 ∧ (908 : ℝ) - 4 = 904 ∧ (4 : ℝ) ≤ 908) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 221 * (a + b) = 221 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1373 * x) / w = 1373 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c h; exact @ek_adaptive a c h
  · exact ek_values
  · intro a b n ha hb h; exact @ek_split a b n ha hb h
  · intro x w hw; exact @ek_scale x w hw
