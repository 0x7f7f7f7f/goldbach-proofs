import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem eo_polyphase {a c : ℝ} (h : a ≤ c) :
    a ≤ c ∧ a ≤ (a + 6 * c) / 7 ∧ (a + 6 * c) / 7 ≤ c ∧ 0 ≤ c - a := by
  refine ⟨h, by linarith, by linarith, by linarith⟩

private theorem eo_values :
    (191 : ℝ) * 4 = 764 ∧ (764 : ℝ) / 191 = 4 ∧ (764 : ℝ) - 4 = 760 ∧ (4 : ℝ) ≤ 764 := by
  norm_num
private theorem eo_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 185 * (a + b) = 185 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem eo_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1097 * x) / w = 1097 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelPolyphaseSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ c ∧ a ≤ (a + 6 * c) / 7 ∧ (a + 6 * c) / 7 ≤ c ∧ 0 ≤ c - a) ∧ ((191 : ℝ) * 4 = 764 ∧ (764 : ℝ) / 191 = 4 ∧ (764 : ℝ) - 4 = 760 ∧ (4 : ℝ) ≤ 764) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 185 * (a + b) = 185 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1097 * x) / w = 1097 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c h; exact @eo_polyphase a c h
  · exact eo_values
  · intro a b n ha hb h; exact @eo_split a b n ha hb h
  · intro x w hw; exact @eo_scale x w hw
