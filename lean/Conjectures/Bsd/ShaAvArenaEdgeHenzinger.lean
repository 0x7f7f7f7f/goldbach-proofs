import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

theorem Conjectures.Bsd.ShaAvArenaEdgeHenzinger : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, 87 * ((e i).natAbs + 86) = 7482 + 87 * (e i).natAbs ∧ Nat.choose ((e i).natAbs + 259) 2 = 33411 + 259 * (e i).natAbs) ∧ (∑ i, ((87 * ((e i).natAbs + 86) : ℕ) : ℝ)) = 7482 * (u.d : ℝ) + 87 * (∑ i, ((e i).natAbs : ℝ)))) := by
  intro u e he
  constructor
  · intro i
    refine ⟨by omega, ?_⟩
    have h := he.1 i
    rw [← Int.natCast_natAbs] at h
    have : (e i).natAbs = 0 ∨ (e i).natAbs = 1 := by omega
    rcases this with h | h <;> rw [h, Nat.choose_two_right]
  · push_cast
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
