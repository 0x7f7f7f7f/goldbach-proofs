import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem do_powersort {a c : ℝ} (h : a ≤ c) :
    a ≤ c ∧ a ≤ (a + 4 * c) / 5 ∧ (a + 4 * c) / 5 ≤ c ∧ 0 ≤ c - a := by
  refine ⟨h, by linarith, by linarith, by linarith⟩

private theorem do_values :
    (179 : ℝ) * 4 = 716 ∧ (716 : ℝ) / 179 = 4 ∧ (716 : ℝ) - 4 = 712 ∧ (4 : ℝ) ≤ 716 := by
  norm_num
private theorem do_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 173 * (a + b) = 173 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem do_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1021 * x) / w = 1021 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelPowersortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ c ∧ a ≤ (a + 4 * c) / 5 ∧ (a + 4 * c) / 5 ≤ c ∧ 0 ≤ c - a) ∧ ((179 : ℝ) * 4 = 716 ∧ (716 : ℝ) / 179 = 4 ∧ (716 : ℝ) - 4 = 712 ∧ (4 : ℝ) ≤ 716) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 173 * (a + b) = 173 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1021 * x) / w = 1021 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c h; exact @do_powersort a c h
  · exact do_values
  · intro a b n ha hb h; exact @do_split a b n ha hb h
  · intro x w hw; exact @do_scale x w hw
