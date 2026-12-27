import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

theorem Conjectures.Bsd.ShaAvArenaEdgeCormen : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, Nat.choose ((e i).natAbs + 251) 2 = 31375 + 251 * (e i).natAbs ∧ ((e i).natAbs + 251) + ((e i).natAbs + 250) = 501 + 2 * (e i).natAbs) ∧ (∑ i, ((Nat.choose ((e i).natAbs + 251) 2 : ℕ) : ℝ)) = 31375 * (u.d : ℝ) + 251 * (∑ i, ((e i).natAbs : ℝ)))) := by
  intro u e he
  have h (i : Fin u.d) : Nat.choose ((e i).natAbs + 251) 2 = 31375 + 251 * (e i).natAbs := by
    rcases (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1 i with hi | hi | hi <;> rw [hi] <;> norm_num [Nat.choose_two_right]
  refine ⟨fun i => ⟨h i, by omega⟩, ?_⟩
  simp only [h, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  ring
