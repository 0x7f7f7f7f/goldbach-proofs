import Mathlib

import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

theorem Conjectures.Bsd.ShaAvArenaEdgeZerbib : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, 47 * ((e i).natAbs + 46) = 2162 + 47 * (e i).natAbs ∧ Nat.choose ((e i).natAbs + 139) 2 = 9591 + 139 * (e i).natAbs) ∧ (∑ i, ((47 * ((e i).natAbs + 46) : ℕ) : ℝ)) = 2162 * (u.d : ℝ) + 47 * (∑ i, ((e i).natAbs : ℝ)))) := by
  intro u e he
  have small (i : Fin u.d) : (e i).natAbs = 0 ∨ (e i).natAbs = 1 := by
    have a := abs_le.mp (he.1 i)
    omega
  constructor
  · intro i
    rcases small i with h | h <;> rw [h] <;> norm_num [Nat.choose_two_right]
  · have ones : (u.d : ℝ) = ∑ _i : Fin u.d, (1 : ℝ) := by simp
    rw [ones]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases small i with h | h <;> rw [h] <;> norm_num [Nat.choose_two_right]
