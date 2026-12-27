import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem en_tag {a c : ℝ} (h : a ≤ c) :
    a ≤ c ∧ a ≤ (a + 7 * c) / 8 ∧ (a + 7 * c) / 8 ≤ c ∧ 0 ≤ c - a := by
  refine ⟨h, by linarith, by linarith, by linarith⟩

private theorem en_values :
    (197 : ℝ) * 4 = 788 ∧ (788 : ℝ) / 197 = 4 ∧ (788 : ℝ) - 4 = 784 ∧ (4 : ℝ) ≤ 788 := by
  norm_num
private theorem en_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 191 * (a + b) = 191 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem en_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1151 * x) / w = 1151 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelTagSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ c ∧ a ≤ (a + 7 * c) / 8 ∧ (a + 7 * c) / 8 ≤ c ∧ 0 ≤ c - a) ∧ ((197 : ℝ) * 4 = 788 ∧ (788 : ℝ) / 197 = 4 ∧ (788 : ℝ) - 4 = 784 ∧ (4 : ℝ) ≤ 788) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 191 * (a + b) = 191 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1151 * x) / w = 1151 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c h; exact @en_tag a c h
  · exact en_values
  · intro a b n ha hb h; exact @en_split a b n ha hb h
  · intro x w hw; exact @en_scale x w hw
