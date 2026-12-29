import Mathlib
import Conjectures.TriangleLogSaving.Ht01.HTGlued

open Finset
open scoped Classical

/-! Four nested columns in the two high bits. -/
namespace HT01

open Finset

def board (U A B V : Words) : Rows := fun x =>
  (if x ∈ U then {0} else ∅) ∪ (if x ∈ A then {1} else ∅) ∪
  (if x ∈ B then {2} else ∅) ∪ (if x ∈ V then {3} else ∅)

structure Nested (l : ℕ) (U A B V : Words) : Prop where
  bound : U ⊆ range (2^l)
  au : A ⊆ U
  bu : B ⊆ U
  va : V ⊆ A
  vb : V ⊆ B

variable {l x y : ℕ} {U A B V : Words}

private theorem mem_column_cell {p : Prop} [Decidable p] {i : ℕ} :
    y ∈ (if p then ({i} : Words) else ∅) ↔ p ∧ y = i := by
  by_cases hp : p <;> simp [hp]

theorem board_mem :
    y ∈ board U A B V x ↔
      ((x ∈ U ∧ y = 0 ∨ x ∈ A ∧ y = 1) ∨ x ∈ B ∧ y = 2) ∨ x ∈ V ∧ y = 3 := by
  simp only [board, mem_union, mem_column_cell]

theorem board_bound (l : ℕ) (U A B V : Words) : RowBound l (board U A B V) := by
  intro r _ i hi
  rw [board_mem] at hi
  rw [mem_range]
  rcases hi with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> decide

private theorem append_cell_card {W : Words} {i : ℕ} {p : Prop} [Decidable p]
    (hi : i ∉ W) :
    (W ∪ (if p then {i} else ∅)).card = W.card + (if p then 1 else 0) := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left hp, union_comm, singleton_union, card_insert_of_notMem hi]
  · simp [hp]

theorem board_card (U A B V : Words) (x : ℕ) :
    (board U A B V x).card =
      (if x ∈ U then 1 else 0) + (if x ∈ A then 1 else 0) +
      (if x ∈ B then 1 else 0) + (if x ∈ V then 1 else 0) := by
  unfold board
  rw [append_cell_card (by simp [mem_column_cell]),
    append_cell_card (by simp [mem_column_cell]),
    append_cell_card (by simp [mem_column_cell])]
  by_cases hx : x ∈ U <;> simp [hx]

/-- A nested row is already compressed. Its only possible two-point
configurations are the first and the second coordinate axes. -/
theorem Nested.fixed (h : Nested l U A B V) (x : ℕ) :
    sortBits 2 (board U A B V x) = board U A B V x := by
  by_cases hv : x ∈ V
  · simp only [board, ite_eq_left hv, ite_eq_left (h.va hv), ite_eq_left (h.vb hv),
      ite_eq_left (h.au (h.va hv))]
    decide +kernel
  by_cases ha : x ∈ A
  · by_cases hb : x ∈ B <;> simp [board, hv, ha, hb, h.au ha] <;> decide +kernel
  by_cases hb : x ∈ B
  · simp [board, hv, ha, hb, h.bu hb]
    decide +kernel
  by_cases hu : x ∈ U <;> simp [board, hv, ha, hb, hu] <;> decide +kernel

private theorem Nested.col_eq (h : Nested l U A B V) {i : ℕ} {W : Words}
    (hw : W ⊆ U) (hm : ∀ r, i ∈ board U A B V r ↔ r ∈ W) :
    col l 2 i (board U A B V) = W := by
  ext r
  rw [col, mem_filter, h.fixed, hm]
  exact ⟨fun hr => hr.2, fun hr => ⟨h.bound (hw hr), hr⟩⟩

theorem Nested.col_zero (h : Nested l U A B V) :
    col l 2 0 (board U A B V) = U :=
  h.col_eq (Subset.refl _) (by intro r; simp [board_mem])

theorem Nested.col_one (h : Nested l U A B V) :
    col l 2 1 (board U A B V) = A :=
  h.col_eq h.au (by intro r; simp [board_mem])

theorem Nested.col_two (h : Nested l U A B V) :
    col l 2 2 (board U A B V) = B :=
  h.col_eq h.bu (by intro r; simp [board_mem])

theorem Nested.col_three (h : Nested l U A B V) :
    col l 2 3 (board U A B V) = V :=
  h.col_eq (h.va.trans h.au) (by intro r; simp [board_mem])

/-- Assemble a ball from four column profiles with the appropriate shifts. -/
theorem Nested.profile_ball (h : Nested l U A B V) (j : ℤ)
    (hu : sortBits l U = ball l j) (ha : sortBits l A = ball l (j-1))
    (hb : sortBits l B = ball l (j-1)) (hv : sortBits l V = ball l (j-2)) :
    sortBits (2+l) (pack l (board U A B V)) = ball (2+l) j := by
  apply sortBits_pack_ball
  intro y hy
  change y < 4 at hy
  interval_cases y
  · rw [h.col_zero, hu, show wt 2 0 = 0 by decide]
    simp
  · rw [h.col_one, ha, show wt 2 1 = 1 by decide]
    simp
  · rw [h.col_two, hb, show wt 2 2 = 1 by decide]
    simp
  · rw [h.col_three, hv, show wt 2 3 = 2 by decide]
    norm_num

end HT01

namespace HT01
open Finset BinaryTiles

/-- The column data required of the section at low residue two. -/
structure Inner (p : ℕ) (P : Rows) (R : Words) : Prop where
  bound : RowBound (2*p+1) P
  paired : MatchAt (2*p+1) (revBits (2*p+1)) P
  rank : ∀ x ∈ R, x < 2^(2*p+1) ∧ wt (2*p+1) x + 2 = p
  lo : sortBits (2*p+1) (col (2*p+1) 2 0 P) =
    ball (2*p+1) p \ expand (belt p) 0
  one : sortBits (2*p+1) (col (2*p+1) 2 1 P) =
    ball (2*p+1) ((p : ℤ)-3) ∪ R
  two : sortBits (2*p+1) (col (2*p+1) 2 2 P) =
    ball (2*p+1) ((p : ℤ)-3) ∪ R
  hi : sortBits (2*p+1) (col (2*p+1) 2 3 P) =
    ball (2*p+1) ((p : ℤ)-4)

end HT01
