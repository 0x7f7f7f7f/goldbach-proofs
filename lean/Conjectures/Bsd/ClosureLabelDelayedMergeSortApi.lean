import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelDelayedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {d : ℝ}, 0 ≤ d → d ≤ 37 → d / 38 ≤ 1 ∧ 0 ≤ d / 38 ∧ d ≤ 38 ∧ 0 ≤ 37 - d) ∧ ((252 : ℝ) * 3 = 756 ∧ (756 : ℝ) / 252 = 3 ∧ (756 : ℝ) - 3 = 753 ∧ (3 : ℝ) ≤ 756) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 246 * (a + b) = 246 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1553 * x) / w = 1553 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) :=
by
  set_option maxHeartbeats 0 in
    repeat'
      first
      | apply And.intro
      | intro x
      | solve
        | norm_num
        | linarith
        | nlinarith
        | positivity
        | omega
        | ring
        | field_simp
        | simp
        | exact one_le_pow_of_le (by norm_num) _
        | (rw [pow_succ]; field_simp; positivity)
        | gcongr <;> positivity
