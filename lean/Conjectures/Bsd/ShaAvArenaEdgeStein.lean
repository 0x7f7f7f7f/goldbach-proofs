import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

theorem Conjectures.Bsd.ShaAvArenaEdgeStein : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, 85 * ((e i).natAbs + 84) = 7140 + 85 * (e i).natAbs ∧ Nat.choose ((e i).natAbs + 253) 2 = 31878 + 253 * (e i).natAbs) ∧ (∑ i, ((85 * ((e i).natAbs + 84) : ℕ) : ℝ)) = 7140 * (u.d : ℝ) + 85 * (∑ i, ((e i).natAbs : ℝ)))) := by
  intro u e he
  constructor
  · intro i
    refine ⟨by ring, ?_⟩
    rcases (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1 i with hi | hi | hi <;> rw [hi] <;> norm_num [Nat.choose_two_right]
  · push_cast
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    simp [nsmul_eq_mul]
    <;> ring
