import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelNumberedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {d : ℝ}, 0 ≤ d → d ≤ 67 → d / 68 ≤ 1 ∧ 0 ≤ d / 68 ∧ d ≤ 68 ∧ 0 ≤ 67 - d) ∧ ((342 : ℝ) * 3 = 1026 ∧ (1026 : ℝ) / 342 = 3 ∧ (1026 : ℝ) - 3 = 1023 ∧ (3 : ℝ) ≤ 1026) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 336 * (a + b) = 336 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2239 * x) / w = 2239 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) :=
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
        | simp_all
        | exact one_le_pow_of_le (by norm_num) _
        | (rw [pow_succ]; field_simp; positivity)
        | gcongr <;> positivity
        | (rw [Nat.choose_two_right]; ring)
        | (simp_rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
        | (simp only [Nat.choose_one_right]; omega)
        | (push_cast [Finset.sum_add_distrib]; simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
