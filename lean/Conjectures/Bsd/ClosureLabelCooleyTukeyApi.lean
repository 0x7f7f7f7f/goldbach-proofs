import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelCooleyTukeyApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {u v : ℝ}, (u + v) * (u + v) + (u - v) * (u - v) = 2 * (u * u + v * v) ∧ (u + v) + (u - v) = 2 * u ∧ (u + v) - (u - v) = 2 * v ∧ 0 ≤ (u - v) * (u - v)) ∧ ((113 : ℝ) * 4 = 452 ∧ (452 : ℝ) / 113 = 4 ∧ (452 : ℝ) - 4 = 448 ∧ (4 : ℝ) ≤ 452) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 107 * (a + b) = 107 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (577 * x) / w = 577 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, by norm_num, ?_, ?_⟩
  · intro u v
    exact ⟨by ring, by ring, by ring, mul_self_nonneg _⟩
  · intro a b n ha hb h
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro x w hw
    exact ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩
