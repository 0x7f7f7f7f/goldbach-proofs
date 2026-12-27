import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

theorem Conjectures.Bsd.ShaAvArenaEdgeMeyer : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, Nat.choose ((e i).natAbs + 237) 2 = 27966 + 237 * (e i).natAbs ∧ ((e i).natAbs + 237) + ((e i).natAbs + 236) = 473 + 2 * (e i).natAbs) ∧ (∑ i, ((Nat.choose ((e i).natAbs + 237) 2 : ℕ) : ℝ)) = 27966 * (u.d : ℝ) + 237 * (∑ i, ((e i).natAbs : ℝ)))) := by
  intro u e he
  have hcoord : ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun i => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1 i
  have hpoint : ∀ i, Nat.choose ((e i).natAbs + 237) 2 = 27966 + 237 * (e i).natAbs ∧
      ((e i).natAbs + 237) + ((e i).natAbs + 236) = 473 + 2 * (e i).natAbs := by
    intro i
    rcases hcoord i with h | h | h
    · have hi : (e i).natAbs = 1 := by rw [h]; norm_num
      rw [hi]
      norm_num [Nat.choose_two_right]
    · have hi : (e i).natAbs = 0 := by rw [h]; norm_num
      rw [hi]
      norm_num [Nat.choose_two_right]
    · have hi : (e i).natAbs = 1 := by rw [h]; norm_num
      rw [hi]
      norm_num [Nat.choose_two_right]
  refine ⟨hpoint, ?_⟩
  calc
    (∑ i, ((Nat.choose ((e i).natAbs + 237) 2 : ℕ) : ℝ))
        = ∑ i, ((27966 + 237 * (e i).natAbs : ℕ) : ℝ) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [(hpoint i).1]
    _ = ∑ i, ((27966 : ℝ) + 237 * ((e i).natAbs : ℝ)) := by
            apply Finset.sum_congr rfl
            intro i _
            push_cast
            ring
    _ = 27966 * (u.d : ℝ) + 237 * (∑ i, ((e i).natAbs : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            simp
            ring
