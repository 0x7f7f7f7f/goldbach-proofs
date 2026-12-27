import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

theorem Conjectures.Bsd.ShaAvArenaEdgeKhot : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, 65 * ((e i).natAbs + 64) = 4160 + 65 * (e i).natAbs ∧ Nat.choose ((e i).natAbs + 193) 2 = 18528 + 193 * (e i).natAbs) ∧ (∑ i, ((65 * ((e i).natAbs + 64) : ℕ) : ℝ)) = 4160 * (u.d : ℝ) + 65 * (∑ i, ((e i).natAbs : ℝ)))) := by
  intro u e he
  have hcoord : ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun i => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1 i
  have hpoint : ∀ i, 65 * ((e i).natAbs + 64) = 4160 + 65 * (e i).natAbs ∧
      Nat.choose ((e i).natAbs + 193) 2 = 18528 + 193 * (e i).natAbs := by
    intro i
    constructor
    · ring
    · rcases hcoord i with h | h | h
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
    (∑ i, ((65 * ((e i).natAbs + 64) : ℕ) : ℝ))
        = ∑ i, ((4160 : ℝ) + 65 * ((e i).natAbs : ℝ)) := by
            apply Finset.sum_congr rfl
            intro i _
            push_cast
            ring
    _ = 4160 * (u.d : ℝ) + 65 * (∑ i, ((e i).natAbs : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            simp
            ring
