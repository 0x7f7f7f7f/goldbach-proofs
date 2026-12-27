import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

theorem Conjectures.Bsd.ShaAvArenaEdgeTreglown : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, ((e i).natAbs + 168) + ((e i).natAbs + 167) = 335 + 2 * (e i).natAbs ∧ Nat.choose ((e i).natAbs + 168) 1 = (e i).natAbs + 168) ∧ (∑ i, ((((e i).natAbs + 168) + ((e i).natAbs + 167) : ℕ) : ℝ)) = 335 * (u.d : ℝ) + 2 * (∑ i, ((e i).natAbs : ℝ)))) := by
  intro u e he
  constructor
  · intro i
    constructor
    · omega
    · exact Nat.choose_one_right _
  · calc
      (∑ i, ((((e i).natAbs + 168) + ((e i).natAbs + 167) : ℕ) : ℝ))
          = ∑ i, ((335 : ℝ) + 2 * ((e i).natAbs : ℝ)) := by
              apply Finset.sum_congr rfl
              intro i _
              push_cast
              ring
      _ = 335 * (u.d : ℝ) + 2 * (∑ i, ((e i).natAbs : ℝ)) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
              simp
              ring
