import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeCsaba : (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, 50 * ((e i).natAbs + 49) = 2450 + 50 * (e i).natAbs ∧ Nat.choose ((e i).natAbs + 148) 2 = 10878 + 148 * (e i).natAbs) ∧ (∑ i, ((50 * ((e i).natAbs + 49) : ℕ) : ℝ)) = 2450 * (u.d : ℝ) + 50 * (∑ i, ((e i).natAbs : ℝ))) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  intro u e he
  have hpoint : ∀ i, 50 * ((e i).natAbs + 49) = 2450 + 50 * (e i).natAbs ∧ Nat.choose ((e i).natAbs + 148) 2 = 10878 + 148 * (e i).natAbs := by
    intro i
    rcases hcoord he i with h | h | h <;> rw [h] <;> constructor <;> norm_num [Nat.choose_two_right, Nat.choose_one_right]
  refine ⟨hpoint, ?_⟩
  have h : (∑ i, ((50 * ((e i).natAbs + 49) : ℕ) : ℝ)) =
      ∑ i, (2450 + 50 * ((e i).natAbs : ℝ)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [(hpoint i).1]
    push_cast
    ring
  rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [Finset.sum_const, Finset.card_univ]
  ring
