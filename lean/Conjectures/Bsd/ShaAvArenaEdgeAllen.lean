import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

theorem Conjectures.Bsd.ShaAvArenaEdgeAllen : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, Nat.choose ((e i).natAbs + 125) 2 = 7750 + 125 * (e i).natAbs ∧ ((e i).natAbs + 125) + ((e i).natAbs + 124) = 249 + 2 * (e i).natAbs) ∧ (∑ i, ((Nat.choose ((e i).natAbs + 125) 2 : ℕ) : ℝ)) = 7750 * (u.d : ℝ) + 125 * (∑ i, ((e i).natAbs : ℝ)))) := by
  intro u e h
  have pt : (∀ i, Nat.choose ((e i).natAbs + 125) 2 = 7750 + 125 * (e i).natAbs ∧ ((e i).natAbs + 125) + ((e i).natAbs + 124) = 249 + 2 * (e i).natAbs) := by
    intro i
    rcases (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 h).2.1 i with hi | hi | hi <;> rw [hi] <;> norm_num [Nat.choose_two_right]
  refine ⟨pt,?_⟩
  simp_rw [fun i => (pt i).1]
  push_cast
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring
