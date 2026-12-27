import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

theorem Conjectures.Bsd.ShaAvArenaEdgeKannan : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, Nat.choose ((e i).natAbs + 245) 2 = 29890 + 245 * (e i).natAbs ∧ ((e i).natAbs + 245) + ((e i).natAbs + 244) = 489 + 2 * (e i).natAbs) ∧ (∑ i, ((Nat.choose ((e i).natAbs + 245) 2 : ℕ) : ℝ)) = 29890 * (u.d : ℝ) + 245 * (∑ i, ((e i).natAbs : ℝ)))) := by
  intro u e he
  have eq (i) : Nat.choose ((e i).natAbs + 245) 2 = 29890 + 245 * (e i).natAbs := by
    have h := he.1 i
    rw [← Int.natCast_natAbs] at h
    have : (e i).natAbs = 0 ∨ (e i).natAbs = 1 := by omega
    rcases this with h | h <;> rw [h, Nat.choose_two_right] <;> norm_num
  refine ⟨fun i => ⟨eq i, by omega⟩, ?_⟩
  simp_rw [eq]
  push_cast
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring
