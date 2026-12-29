import Mathlib
import Conjectures.TriangleLogSaving.Ht01.HTRealize
import Conjectures.TriangleLogSaving.Ht01.HTNeighbor
import Conjectures.TriangleLogSaving.Ht01.HTLand

open Finset
open scoped Classical

/-! Splitting the walk bound, with the two zero-parameter solutions. -/

namespace HT01.Lift

open Finset BinaryTiles

variable {δ n A : ℕ} {a : ℤ}

/-- A walk never climbs higher than its total number of up-steps. -/
theorem height_le_wt (n x : ℕ) : height n x ≤ (wt n x : ℤ) := by
  induction n generalizing x with
  | zero => simp [height, wt, decode]
  | succ n ih =>
    obtain ⟨u, rfl | rfl⟩ : ∃ u, x = 2*u+0 ∨ x = 2*u+1 := ⟨x/2, by omega⟩
    · rw [wt_even, add_zero, height_even]
      have := ih u
      omega
    · rw [wt_odd, height_odd]
      have := ih u
      omega

theorem pool_step {δ n : ℕ} {a : ℤ}
    (h : δ = 0 ∨ 0 < 2*a - (n+1 : ℕ) + δ) :
    pool δ (n+1) a = merge (pool δ n a) (pool δ n (a-1)) := by
  ext x
  obtain ⟨u, rfl | rfl⟩ : ∃ u, x = 2*u+0 ∨ x = 2*u+1 := ⟨x/2, by omega⟩
  · rw [mem_merge_zero]
    simp only [pool, level, mem_filter, mem_range, pow_succ, wt_even]
    rw [add_zero, height_even]
    omega
  · rw [mem_merge_one]
    simp only [pool, level, mem_filter, mem_range, pow_succ, wt_odd, height_odd]
    omega

theorem pool_empty (hd : δ ≠ 0) (h : 2*a - n + δ ≤ 0) : pool δ n a = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  have hp := (mem_filter.mp hx).2
  have := height_nonneg n x
  omega

theorem pool_complete (h : δ = 0 ∨ (n : ℤ)-a < δ) : pool δ n a = level n a := by
  apply filter_true_of_mem
  intro x hx
  have he := (mem_filter.mp hx).2
  have := height_le_wt n x
  omega

theorem pool_above (h : (n : ℤ) < a) : pool δ n a = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  have he := (mem_filter.mp (mem_filter.mp hx).1).2
  have hw : wt n x ≤ n := by simpa [wt] using card_le_card (decode_bound n x)
  omega

theorem level_top (n : ℕ) : level n n = {onesWord n} := by
  ext x
  rw [level, mem_filter, mem_singleton]
  constructor
  · rintro ⟨hx, hw⟩
    by_contra h
    have h' := mem_erase.mpr ⟨h, hx⟩
    rw [erase_onesWord] at h'
    have := (mem_filter.mp h').2
    omega
  · rintro rfl
    exact ⟨mem_range.mpr (onesWord_lt n), by rw [wt_onesWord]⟩

theorem P_zero (hd : PDomain δ A 0) : P δ A 0 := by
  have ha : δ ≤ A := by unfold PDomain at hd; omega
  dsimp only [P, Nat.add_zero]
  rw [word_zero, ite_eq_left (by simp), ← Nat.cast_sub ha, pool_complete (by omega), level_top]
  apply Sol.all_residual
  rw [sub_add_cancel, level_top]

theorem G_zero (hd : GDomain δ A 0) : G δ A 0 := by
  have ha : δ ≤ A := by unfold GDomain PDomain at hd; omega
  dsimp only [G, Nat.add_zero]
  rw [word_zero, ← Nat.cast_sub ha, pool_above (by omega)]
  apply Sol.empty
  rw [level_top]

end HT01.Lift
