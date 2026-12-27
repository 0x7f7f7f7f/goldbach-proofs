import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hm_windowed {a c : ℝ} (h : a ≤ c) :
    a ≤ c ∧ a ≤ (a + 25 * c) / 26 ∧ (a + 25 * c) / 26 ≤ c ∧ 0 ≤ c - a := by
  refine ⟨h, by linarith, by linarith, by linarith⟩

private theorem hm_values :
    (305 : ℝ) * 3 = 915 ∧ (915 : ℝ) / 305 = 3 ∧ (915 : ℝ) - 3 = 912 ∧ (3 : ℝ) ≤ 915 := by
  norm_num
private theorem hm_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 299 * (a + b) = 299 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hm_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1973 * x) / w = 1973 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelWindowedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ c ∧ a ≤ (a + 25 * c) / 26 ∧ (a + 25 * c) / 26 ≤ c ∧ 0 ≤ c - a) ∧ ((305 : ℝ) * 3 = 915 ∧ (915 : ℝ) / 305 = 3 ∧ (915 : ℝ) - 3 = 912 ∧ (3 : ℝ) ≤ 915) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 299 * (a + b) = 299 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1973 * x) / w = 1973 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c h; exact @hm_windowed a c h
  · exact hm_values
  · intro a b n ha hb h; exact @hm_split a b n ha hb h
  · intro x w hw; exact @hm_scale x w hw
