import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

theorem Conjectures.Bsd.ShaAvArenaEdgeJanzer : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, Nat.choose ((e i).natAbs + 153) 2 = 11628 + 153 * (e i).natAbs ∧ ((e i).natAbs + 153) + ((e i).natAbs + 152) = 305 + 2 * (e i).natAbs) ∧ (∑ i, ((Nat.choose ((e i).natAbs + 153) 2 : ℕ) : ℝ)) = 11628 * (u.d : ℝ) + 153 * (∑ i, ((e i).natAbs : ℝ)))) := by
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
    rcases hnat i with h | h <;> rw [h] <;> first | norm_num [Nat.choose] | omega | ring1
  · calc (∑ i : Fin u.d, ((((Nat.choose ((e i).natAbs + 153) 2 ) ) : ℕ) : ℝ))
        = ∑ i : Fin u.d, (11628 + 153 * ((e i).natAbs : ℝ)) := by
          apply Finset.sum_congr rfl
          intro i _
          rcases hnat i with h | h <;> rw [h] <;> norm_num [Nat.choose]
      _ = 11628 * (u.d : ℝ) + 153 * (∑ i, ((e i).natAbs : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Finset.mul_sum]
          ring
