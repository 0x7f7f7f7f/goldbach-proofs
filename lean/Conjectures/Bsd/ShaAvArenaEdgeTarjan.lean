import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

theorem Conjectures.Bsd.ShaAvArenaEdgeTarjan : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, 76 * ((e i).natAbs + 75) = 5700 + 76 * (e i).natAbs ∧ Nat.choose ((e i).natAbs + 226) 2 = 25425 + 226 * (e i).natAbs) ∧ (∑ i, ((76 * ((e i).natAbs + 75) : ℕ) : ℝ)) = 5700 * (u.d : ℝ) + 76 * (∑ i, ((e i).natAbs : ℝ)))) := by
  intro u e he
  have point : ∀ i, 76 * ((e i).natAbs + 75) = 5700 + 76 * (e i).natAbs ∧ Nat.choose ((e i).natAbs + 226) 2 = 25425 + 226 * (e i).natAbs := by
    intro i
    rcases (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1 i with hi | hi | hi <;>
      rw [hi] <;> norm_num [Nat.choose_two_right, Nat.choose_one_right]
  refine ⟨point, ?_⟩
  simp_rw [fun i => (point i).1]
  push_cast
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  <;> ring
