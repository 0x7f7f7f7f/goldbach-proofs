import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV

theorem Conjectures.Bsd.ShaAvArenaEdgeMassBounds : (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → 1 ≤ ∑ i, (e i).natAbs ∧ (∑ i, (e i).natAbs) ≤ u.d) := by
  intro u e he
  obtain ⟨hb, hne⟩ := he
  have hcoord : ∀ i, (e i).natAbs ≤ 1 := by
    intro i
    have h := hb i
    have hcases : e i = -1 ∨ e i = 0 ∨ e i = 1 := by have h2 := abs_le.mp h; omega
    rcases hcases with h1 | h1 | h1 <;> simp [h1]
  have hex : ∃ i, e i ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hne (funext hcon)
  obtain ⟨i, hi⟩ := hex
  constructor
  · calc 1 ≤ (e i).natAbs := Int.natAbs_pos.mpr hi
      _ ≤ ∑ j, (e j).natAbs :=
        Finset.single_le_sum (f := fun j => (e j).natAbs) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  · calc (∑ j, (e j).natAbs) ≤ ∑ _j : Fin u.d, 1 :=
        Finset.sum_le_sum fun j _ => hcoord j
      _ = u.d := by simp
