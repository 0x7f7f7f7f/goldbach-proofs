import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

theorem Conjectures.Bsd.ShaAvArenaEdgeKindler : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, ((e i).natAbs + 188) + ((e i).natAbs + 187) = 375 + 2 * (e i).natAbs ∧ Nat.choose ((e i).natAbs + 188) 1 = (e i).natAbs + 188) ∧ (∑ i, ((((e i).natAbs + 188) + ((e i).natAbs + 187) : ℕ) : ℝ)) = 375 * (u.d : ℝ) + 2 * (∑ i, ((e i).natAbs : ℝ)))) :=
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
        | (rw [Nat.choose_two_right]; ring)
        | (simp_rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
        | (simp only [Nat.choose_one_right]; omega)
        | (push_cast [Finset.sum_add_distrib]; simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
