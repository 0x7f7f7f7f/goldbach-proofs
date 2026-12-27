import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hp_ping {a c : ℝ} (h : a ≤ c) :
    a ≤ c ∧ a ≤ (a + 24 * c) / 25 ∧ (a + 24 * c) / 25 ≤ c ∧ 0 ≤ c - a := by
  refine ⟨h, by linarith, by linarith, by linarith⟩

private theorem hp_values :
    (299 : ℝ) * 4 = 1196 ∧ (1196 : ℝ) / 299 = 4 ∧ (1196 : ℝ) - 4 = 1192 ∧ (4 : ℝ) ≤ 1196 := by
  norm_num
private theorem hp_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 293 * (a + b) = 293 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hp_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1907 * x) / w = 1907 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelPingPongMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ c ∧ a ≤ (a + 24 * c) / 25 ∧ (a + 24 * c) / 25 ≤ c ∧ 0 ≤ c - a) ∧ ((299 : ℝ) * 4 = 1196 ∧ (1196 : ℝ) / 299 = 4 ∧ (1196 : ℝ) - 4 = 1192 ∧ (4 : ℝ) ≤ 1196) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 293 * (a + b) = 293 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1907 * x) / w = 1907 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c h; exact @hp_ping a c h
  · exact hp_values
  · intro a b n ha hb h; exact @hp_split a b n ha hb h
  · intro x w hw; exact @hp_scale x w hw
