import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelFourteenWayMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 19 → t / 20 ≤ 1 ∧ 0 ≤ t / 20 ∧ t + (19 - t) = 19 ∧ 0 ≤ 19 - t) ∧ ((261 : ℝ) * 4 = 1044 ∧ (1044 : ℝ) / 261 = 4 ∧ (1044 : ℝ) - 4 = 1040 ∧ (4 : ℝ) ≤ 1044) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 255 * (a + b) = 255 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1609 * x) / w = 1609 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) :=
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
