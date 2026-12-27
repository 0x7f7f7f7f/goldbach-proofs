import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hk_rolled {a c : ℝ} (h : a ≤ c) :
    a ≤ c ∧ a ≤ (a + 44 * c) / 45 ∧ (a + 44 * c) / 45 ≤ c ∧ 0 ≤ c - a := by
  refine ⟨h, by linarith, by linarith, by linarith⟩

private theorem hk_values :
    (419 : ℝ) * 4 = 1676 ∧ (1676 : ℝ) / 419 = 4 ∧ (1676 : ℝ) - 4 = 1672 ∧ (4 : ℝ) ≤ 1676 := by
  norm_num
private theorem hk_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 413 * (a + b) = 413 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hk_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2833 * x) / w = 2833 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelRolledMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ c ∧ a ≤ (a + 44 * c) / 45 ∧ (a + 44 * c) / 45 ≤ c ∧ 0 ≤ c - a) ∧ ((419 : ℝ) * 4 = 1676 ∧ (1676 : ℝ) / 419 = 4 ∧ (1676 : ℝ) - 4 = 1672 ∧ (4 : ℝ) ≤ 1676) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 413 * (a + b) = 413 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2833 * x) / w = 2833 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c h; exact @hk_rolled a c h
  · exact hk_values
  · intro a b n ha hb h; exact @hk_split a b n ha hb h
  · intro x w hw; exact @hk_scale x w hw
