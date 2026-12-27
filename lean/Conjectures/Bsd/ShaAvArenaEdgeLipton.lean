import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

theorem Conjectures.Bsd.ShaAvArenaEdgeLipton : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, ((e i).natAbs + 246) + ((e i).natAbs + 245) = 491 + 2 * (e i).natAbs ∧ Nat.choose ((e i).natAbs + 246) 1 = (e i).natAbs + 246) ∧ (∑ i, ((((e i).natAbs + 246) + ((e i).natAbs + 245) : ℕ) : ℝ)) = 491 * (u.d : ℝ) + 2 * (∑ i, ((e i).natAbs : ℝ)))) := by
  intro u e _
  constructor
  · intro i
    exact ⟨by omega, Nat.choose_one_right _⟩
  · push_cast
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
