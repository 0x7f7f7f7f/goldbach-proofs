import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanVillarceau : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (R t u : ℝ) (q r : E), u = (10 * R - 3 * t) ^ 2 + 11 * t ^ 2 → dist q r = u → u - 11 * t ^ 2 = (10 * R - 3 * t) ^ 2 ∧ u = 100 * R ^ 2 - 60 * R * t + 20 * t ^ 2 ∧ p.d q r = (10 * R - 3 * t) ^ 2 + 11 * t ^ 2)) :=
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
