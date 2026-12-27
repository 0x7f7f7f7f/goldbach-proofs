import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem fr_online {t : ℝ} (ht : 0 ≤ t) (htN : t ≤ 16) :
    t / 17 ≤ 1 ∧ 0 ≤ t / 17 ∧ t + (16 - t) = 16 ∧ 0 ≤ 16 - t := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem fr_values :
    (243 : ℝ) * 4 = 972 ∧ (972 : ℝ) / 243 = 4 ∧ (972 : ℝ) - 4 = 968 ∧ (4 : ℝ) ≤ 972 := by
  norm_num
private theorem fr_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 237 * (a + b) = 237 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem fr_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1487 * x) / w = 1487 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelOnlineMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 16 → t / 17 ≤ 1 ∧ 0 ≤ t / 17 ∧ t + (16 - t) = 16 ∧ 0 ≤ 16 - t) ∧ ((243 : ℝ) * 4 = 972 ∧ (972 : ℝ) / 243 = 4 ∧ (972 : ℝ) - 4 = 968 ∧ (4 : ℝ) ≤ 972) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 237 * (a + b) = 237 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1487 * x) / w = 1487 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht htN; exact @fr_online t ht htN
  · exact fr_values
  · intro a b n ha hb h; exact @fr_split a b n ha hb h
  · intro x w hw; exact @fr_scale x w hw
