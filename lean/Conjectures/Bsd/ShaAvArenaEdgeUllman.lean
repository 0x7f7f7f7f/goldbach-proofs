import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

theorem Conjectures.Bsd.ShaAvArenaEdgeUllman : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, 84 * ((e i).natAbs + 83) = 6972 + 84 * (e i).natAbs ∧ Nat.choose ((e i).natAbs + 250) 2 = 31125 + 250 * (e i).natAbs) ∧ (∑ i, ((84 * ((e i).natAbs + 83) : ℕ) : ℝ)) = 6972 * (u.d : ℝ) + 84 * (∑ i, ((e i).natAbs : ℝ)))) := by
  intro u e he
  have h (i : Fin u.d) : 84 * ((e i).natAbs + 83) = 6972 + 84 * (e i).natAbs := by omega
  constructor
  · intro i
    refine ⟨h i, ?_⟩
    have hi := abs_le.mp (he.1 i)
    have hs : (e i).natAbs = 0 ∨ (e i).natAbs = 1 := by omega
    rw [Nat.choose_two_right]
    rcases hs with h0 | h1
    · norm_num [h0]
    · norm_num [h1]
  · simp only [h, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
