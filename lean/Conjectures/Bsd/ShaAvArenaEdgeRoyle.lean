import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

theorem Conjectures.Bsd.ShaAvArenaEdgeRoyle : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, 27 * ((e i).natAbs + 26) = 702 + 27 * (e i).natAbs ∧ Nat.choose ((e i).natAbs + 79) 2 = 3081 + 79 * (e i).natAbs) ∧ (∑ i, ((27 * ((e i).natAbs + 26) : ℕ) : ℝ)) = 702 * (u.d : ℝ) + 27 * (∑ i, ((e i).natAbs : ℝ)))) := by
  intro u e he
  have hcoord : ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 := by
    intro i
    have h := he.1 i
    rw [abs_le] at h
    omega
  have hnat (i : Fin u.d) : (e i).natAbs = 0 ∨ (e i).natAbs = 1 := by
    rcases hcoord i with h | h | h <;> simp [h]
  refine ⟨?_, ?_⟩
  · intro i
    rcases hnat i with h | h <;> rw [h] <;> first | norm_num [Nat.choose] | decide
  · calc (∑ i : Fin u.d, ((((27 * ((e i).natAbs + 26) ) ) : ℕ) : ℝ))
        = ∑ i : Fin u.d, (702 + 27 * ((e i).natAbs : ℝ)) := by
          apply Finset.sum_congr rfl
          intro i _
          rcases hnat i with h | h <;> rw [h] <;> norm_num [Nat.choose]
      _ = 702 * (u.d : ℝ) + 27 * (∑ i, ((e i).natAbs : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Finset.mul_sum]
          ring
