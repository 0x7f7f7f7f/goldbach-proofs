import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

theorem Conjectures.Bsd.ShaAvArenaEdgeDemaine : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, ((e i).natAbs + 254) + ((e i).natAbs + 253) = 507 + 2 * (e i).natAbs ∧ Nat.choose ((e i).natAbs + 254) 1 = (e i).natAbs + 254) ∧ (∑ i, ((((e i).natAbs + 254) + ((e i).natAbs + 253) : ℕ) : ℝ)) = 507 * (u.d : ℝ) + 2 * (∑ i, ((e i).natAbs : ℝ)))) := by
  intro u e _
  constructor
  · intro i
    exact ⟨by omega, Nat.choose_one_right _⟩
  · push_cast
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
