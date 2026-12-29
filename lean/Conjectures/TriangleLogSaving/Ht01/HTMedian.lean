import Mathlib
import Conjectures.TriangleLogSaving.Ht01.HTCentral
import Conjectures.TriangleLogSaving.Ht01.HTLiftSpec

open Finset
open scoped Classical

/-! The central case of the unrestricted lift. The highest bit gives a two-place
row over each low word. Empty the lower position at the boundary and colour
both possible donor ranks by the height of the low word. -/

namespace HT01.Lift

open Finset

private def medianHoles (l : ℕ) (j : ℤ) : Words :=
  (level (1+l) j).filter fun x => x / 2^l = 0

private def medianColour (l : ℕ) (j : ℤ) (c : Bool) : Words :=
  (level (1+l) (j+1)).filter fun x =>
    (height l (x % 2^l) + (if c then 1 else 0)) % 2 = 0

private theorem medianData (l : ℕ) (j : ℤ) :
    Data (1+l) j (level (1+l) (j+1)) ∅ ∅ (medianHoles l j) (medianColour l j) := by
  refine ⟨Subset.refl _, empty_subset _, empty_subset _, filter_subset _ _,
    disjoint_empty_right _, ?_, ?_⟩
  · ext x
    simp only [medianColour, mem_union, mem_filter, sdiff_empty, Bool.false_eq_true,
      ↓reduceIte]
    by_cases hx : x ∈ level (1+l) (j+1) <;> simp [hx]
    omega
  · rw [disjoint_left]
    intro x hx hy
    simp only [medianColour, mem_filter, Bool.false_eq_true, ↓reduceIte] at hx hy
    omega

private def medianRow (w j k : ℤ) : Words :=
  if w < j then {0, 1}
  else if w = j ∧ k % 2 = 0 then {1}
  else if w = j+1 ∧ k % 2 = 0 then {0}
  else ∅

private theorem medianMem (w j k : ℤ) {y : ℕ} (hy : y < 2^1) :
    y ∈ medianRow w j k ↔
      ((y : ℤ) + w ≤ j ∧ ¬((y : ℤ) + w = j ∧ y = 0)) ∨
      ((y : ℤ) + w = j+1 ∧ k % 2 = 0) := by
  change y < 2 at hy
  unfold medianRow
  split_ifs <;> simp <;> omega

private theorem medianSorted (w j k : ℤ) :
    (0 ∈ sortBits 1 (medianRow w j k) ↔ w < j ∨ (w ≤ j+1 ∧ k % 2 = 0)) ∧
    (1 ∈ sortBits 1 (medianRow w j k) ↔ w ≤ j-1) := by
  have h₂ : sortBits 1 {0,1} = {0,1} := by decide
  have h₁ : sortBits 1 {1} = {0} := by decide
  have h₀ : sortBits 1 {0} = {0} := by decide
  have he : sortBits 1 ∅ = ∅ := by decide
  unfold medianRow
  split_ifs <;> simp [h₂, h₁, h₀, he] <;> omega

private theorem medianSol (l : ℕ) (j : ℤ) (hl : 2*j+1 = l) :
    Sol (1+l) j (level (1+l) (j+1)) ∅ ∅ := by
  refine ⟨medianHoles l j, medianColour l j, medianData l j, ?_⟩
  intro c b
  simp only [input, sw, sdiff_empty, union_empty, ite_self]
  let u : ℤ := if c then 1 else 0
  let R : Rows := fun r => medianRow (wt l r) j (height l r + u)
  have eq : (ball (1+l) j \ medianHoles l j) ∪ medianColour l j c = pack l R := by
    have bound : ∀ r < 2^l, R r ⊆ range (2^1) := by
      intro r _
      unfold R medianRow
      split_ifs <;> decide
    refine pack_ext_bounded
      (union_subset (sdiff_subset.trans (filter_subset _ _))
        ((filter_subset _ _).trans (filter_subset _ _))) (pack_range bound) ?_
    intro r hr y hy
    have hw : wt 1 y = y := by
      change y < 2 at hy
      interval_cases y <;> decide
    rw [pack_mem hr]
    simp only [ball, medianHoles, medianColour, level, mem_union, mem_sdiff, mem_filter,
      mem_range, (pack_lt hr).mpr hy, true_and, wt_pack hr hy, hw, Nat.cast_add,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div (by positivity : 0 < 2^l),
      Nat.div_eq_of_lt hr, add_zero]
    exact (medianMem _ _ _ hy).symm
  rw [eq]
  apply sortBits_pack_ball
  intro y hy
  change y < 2 at hy
  interval_cases y
  · have hz : col l 1 0 R = shade l j 0 u := by
      apply filter_congr
      intro r _
      rw [max_eq_right (height_nonneg l r)]
      exact (medianSorted _ _ _).1
    rw [hz, shade_central hl, show wt 1 0 = 0 by decide, Nat.cast_zero, sub_zero]
  · have ho : col l 1 1 R = ball l (j-1) := by
      apply filter_congr
      intro r _
      exact (medianSorted _ _ _).2
    rw [ho, show wt 1 1 = 1 by decide, Nat.cast_one]
    apply sortBits_single_layer (j-1) _ (Subset.refl _)
    intro x hx
    obtain ⟨hx, hw⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, by omega⟩

theorem P_central {a : ℕ} (ha : 0 < a) : P 0 a a := by
  have h := medianSol (a+a-1) ((a : ℤ)-1) (by omega)
  rw [show 1+(a+a-1) = a+a by omega, sub_add_cancel] at h
  simpa [P, pool, ha.ne'] using h

end HT01.Lift
