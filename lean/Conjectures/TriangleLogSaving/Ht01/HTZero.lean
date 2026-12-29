import Mathlib
import Conjectures.TriangleLogSaving.Ht01.HTInnerSpec

open Finset
open scoped Classical

/-! Construction of the exceptional zero section. -/
namespace HT01
open Finset BinaryTiles

namespace ZeroAux

variable {p m x y i : ℕ} {R : Words} {P : Rows}

/-- The exceptional words in the lowest high mask. -/
theorem exceptional_rank (h : x ∈ expand (belt p) 0) :
    x < 2^(2*p+1) ∧ wt (2*p+1) x = p := by
  obtain ⟨z, hz, rfl⟩ := mem_image.mp h
  obtain ⟨hz, hw, _⟩ := mem_filter.mp hz
  rw [mem_range] at hz
  rw [pow_succ, wt_even, hw]
  exact ⟨by omega, rfl⟩

theorem cut_mono {a b : ℤ} (h : a ≤ b) : ball m a ⊆ ball m b :=
  fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, le_trans (mem_filter.mp hx).2 h⟩

theorem cut_fixed (m : ℕ) (j : ℤ) : sortBits m (ball m j) = ball m j :=
  sortBits_single_layer j (cut_mono (by omega)) (Subset.refl _)

def topCol (p : ℕ) : Words := ball (2*p+1) ((p : ℤ)-1) ∪ expand (belt p) 0
def midCol (p : ℕ) (R : Words) : Words := ball (2*p+1) ((p : ℤ)-2) \ R

theorem top_limit (p : ℕ) : topCol p ⊆ ball (2*p+1) p := by
  apply union_subset (cut_mono (by omega))
  intro x hx
  obtain ⟨hx, hw⟩ := exceptional_rank hx
  exact mem_filter.mpr ⟨mem_range.mpr hx, by omega⟩

theorem top_fixed (p : ℕ) : sortBits (2*p+1) (topCol p) = topCol p :=
  sortBits_single_layer p subset_union_left (top_limit p)

theorem mid_lower (hi : Inner p P R) : ball (2*p+1) ((p : ℤ)-3) ⊆ midCol p R := by
  intro x hx
  refine mem_sdiff.mpr ⟨cut_mono (by omega) hx, ?_⟩
  intro hr
  have := (hi.rank x hr).2
  have := (mem_filter.mp hx).2
  omega

theorem mid_fixed (hi : Inner p P R) : sortBits (2*p+1) (midCol p R) = midCol p R := by
  apply sortBits_single_layer ((p : ℤ)-2) _ sdiff_subset
  rw [show (p : ℤ)-2-1 = p-3 by omega]
  exact mid_lower hi

theorem odd_nested (hi : Inner p P R) :
    Nested (2*p+1) (topCol p) (ball (2*p+1) ((p : ℤ)-1))
      (midCol p R) (ball (2*p+1) ((p : ℤ)-3)) := by
  refine ⟨(top_limit p).trans (filter_subset _ _), subset_union_left, ?_,
    cut_mono (by omega), mid_lower hi⟩
  exact sdiff_subset.trans ((cut_mono (by omega)).trans subset_union_left)

/-- Section 0 has only full or empty rows. The two odd sections have their
singletons interchanged before reversing the labels of the last section. -/
theorem valid {D U A B V : Words}
    (hb : RowBound m P) (hm : MatchAt m (revBits m) P) :
    let E := quad m (board D D D D) (board U A B V) P (board U B A V)
    RowBound (m+2) E ∧ MatchAt (m+2) (negAt (2^(m+2))) E := by
  have full (x : ℕ) : tag4 (board D D D D x) = 0 := by
    rw [tag4, board_card]
    split <;> decide
  have same (x : ℕ) : tag4 (board U A B V x) = tag4 (board U B A V x) := by
    rw [tag4, tag4, board_card, board_card]
    congr 1
    omega
  constructor
  · intro r hr
    obtain ⟨x, hx, i, hi, rfl⟩ := slice_cases hr
    rw [quad_at hi]
    interval_cases i
    · exact board_bound m _ _ _ _ x hx
    · exact board_bound m _ _ _ _ x hx
    · exact hb x hx
    · exact board_bound m _ _ _ _ _ ((tree_rev m).maps hx)
  · intro r hr
    obtain ⟨x, hx, i, hi, rfl⟩ := slice_cases hr
    rw [quad_at hi]
    interval_cases i
    · rw [slice_neg_zero hx, quad_at (by decide : 0 < 4)]
      exact (full _).trans (full _).symm
    · rw [slice_neg_pos hx (by decide : 0 < 1) (by decide), quad_at (by decide : 4-1 < 4)]
      change tag4 (board U B A V (revBits m (revBits m x))) = tag4 (board U A B V x)
      rw [revBits_twice hx, same]
    · rw [slice_neg_pos hx (by decide : 0 < 2) (by decide), quad_at (by decide : 4-2 < 4)]
      exact hm x hx
    · rw [slice_neg_pos hx (by decide : 0 < 3) (by decide), quad_at (by decide : 4-3 < 4)]
      exact same _

/-- In a sorted column, first fix the high mask and then read its four sections. -/
theorem column (E U P V : Rows) (i : ℕ) (hx : x < 2^m) :
    col 2 (2+m) (2^m*i+x) (fun j => pack m (four m E U P V j)) =
      board (sortBits m (col m 2 i E)) (sortBits m (col m 2 i U))
        (sortBits m (col m 2 i P)) (sortBits m (col m 2 i V)) x := by
  have rev := (tree_rev m).rows_sort V 2
  ext j
  rw [col, mem_filter, mem_range, board_mem]
  change j < 4 ∧ _ ↔ _
  by_cases hj : j < 4
  · interval_cases j <;> simp [four, rev, sortBits_pack hx]
  · push Not at hj
    omega

theorem lowest (hx : x < 2^(2*p+1)) :
    sortBits 2 (board (ball (2*p+1) ((p : ℤ)-2)) (topCol p)
      (ball (2*p+1) p \ expand (belt p) 0) (topCol p) x) =
    ball 2 ((p : ℤ)-wt (2*p+1) x) ∪
      (if x ∈ expand (belt p) 0 then {2} else ∅) := by
  by_cases h : x ∈ expand (belt p) 0
  · have hw := (exceptional_rank h).2
    have hd : x ∉ ball (2*p+1) ((p : ℤ)-2) := by
      intro hn
      have := (mem_filter.mp hn).2
      omega
    have ht : x ∈ topCol p := mem_union.mpr (.inr h)
    have hl : x ∉ ball (2*p+1) p \ expand (belt p) 0 :=
      fun hn => (mem_sdiff.mp hn).2 h
    simp only [board, hd, ht, hl, h, ite_true, ite_false, hw, sub_self]
    decide +kernel
  · simp only [h, ite_false, union_empty]
    refine sortBits_four_count (board_bound _ _ _ _ _ x hx) ?_
    rw [board_card]
    simp only [topCol, ball, mem_filter, mem_range, hx, true_and, mem_union, mem_sdiff,
      h, or_false, not_false_eq_true, and_true]
    unfold count2
    split_ifs <;> omega

theorem singles (hi : Inner p P R) (hx : x < 2^(2*p+1)) {A B : Words}
    (hs : (A = ball (2*p+1) ((p : ℤ)-1) ∧ B = midCol p R) ∨
          (B = ball (2*p+1) ((p : ℤ)-1) ∧ A = midCol p R)) :
    sortBits 2 (board (ball (2*p+1) ((p : ℤ)-2)) A
      (ball (2*p+1) ((p : ℤ)-3) ∪ R) B x) =
      ball 2 ((p : ℤ)-↑(1 + wt (2*p+1) x)) := by
  refine sortBits_four_count (board_bound _ _ _ _ _ x hx) ?_
  rw [board_card]
  have hc : ∀ a b c d : ℕ, a+b+c+d = a+d+c+b := by intros; omega
  have hc' :
      ∀ a c : ℕ, a+(if x ∈ A then 1 else 0)+c+(if x ∈ B then 1 else 0) =
        a+(if x ∈ ball (2*p+1) ((p : ℤ)-1) then 1 else 0)+c+
        (if x ∈ midCol p R then 1 else 0) := by
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · intros; rfl
    · exact fun a c => hc a _ c _
  rw [hc']
  simp only [midCol, ball, mem_filter, mem_range, hx, true_and, mem_union, mem_sdiff]
  by_cases hr : x ∈ R
  · have hw := (hi.rank x hr).2
    simp only [hr, or_true, not_true_eq_false, and_false, ite_true, ite_false]
    unfold count2
    split_ifs <;> omega
  · simp only [hr, or_false, not_false_eq_true, and_true]
    unfold count2
    split_ifs <;> omega

theorem double (hx : x < 2^(2*p+1)) :
    sortBits 2 (board (ball (2*p+1) ((p : ℤ)-2)) (ball (2*p+1) ((p : ℤ)-3))
      (ball (2*p+1) ((p : ℤ)-4)) (ball (2*p+1) ((p : ℤ)-3)) x) =
    ball 2 ((p : ℤ)-↑(2 + wt (2*p+1) x)) := by
  refine sortBits_four_count (board_bound _ _ _ _ _ x hx) ?_
  rw [board_card]
  simp only [ball, mem_filter, mem_range, hx, true_and]
  unfold count2
  split_ifs <;> omega

theorem profiled (hi : Inner p P R) (hy : y < 2^(2+(2*p+1))) :
    let m := 2*p+1
    let D := ball m ((p : ℤ)-2)
    let A := ball m ((p : ℤ)-1)
    let V := ball m ((p : ℤ)-3)
    let E := board D D D D
    let U := board (topCol p) A (midCol p R) V
    let W := board (topCol p) (midCol p R) A V
    sortBits 2 (col 2 (2+m) y (fun j => pack m (four m E U P W j))) =
      ball 2 ((p : ℤ)-wt (2+m) y) ∪
        (if y ∈ expand (belt p) 0 then {2} else ∅) := by
  dsimp only
  let m := 2*p+1
  let D := ball m ((p : ℤ)-2)
  have e : Nested m D D D D := ⟨filter_subset _ _, Subset.refl _, Subset.refl _,
    Subset.refl _, Subset.refl _⟩
  have u := odd_nested hi
  have v : Nested m (topCol p) (midCol p R) (ball m ((p : ℤ)-1)) (ball m ((p : ℤ)-3)) :=
    ⟨u.bound, u.bu, u.au, u.vb, u.va⟩
  have hpos : 0 < 2^m := by positivity
  rw [pow_add] at hy
  obtain ⟨i, hi', x, hx, rfl⟩ :
      ∃ i < 2^2, ∃ x < 2^m, y = 2^m*i+x :=
    ⟨y/2^m, (Nat.div_lt_iff_lt_mul hpos).mpr hy, y % 2^m, Nat.mod_lt _ hpos,
      (Nat.div_add_mod _ _).symm⟩
  have other {j : ℕ} (hj : 1 ≤ j) : 2^m*j+x ∉ expand (belt p) 0 := by
    intro h
    have hh : 2^m*j+x < 2^m := (exceptional_rank h).1
    have hle := Nat.mul_le_mul_left (2^m) hj
    omega
  rw [column _ _ _ _ _ hx, wt_pack hx hi']
  change i < 4 at hi'
  interval_cases i
  · rw [e.col_zero, u.col_zero, hi.lo, v.col_zero, top_fixed,
      cut_fixed, show wt 2 0 = 0 by decide]
    simp only [zero_add, mul_zero]
    exact lowest hx
  · rw [e.col_one, u.col_one, hi.one, v.col_one, mid_fixed hi,
      cut_fixed, cut_fixed, show wt 2 1 = 1 by decide]
    simp only [other (by decide : 1 ≤ 1), ite_false, union_empty]
    exact singles hi hx (.inl ⟨rfl, rfl⟩)
  · rw [e.col_two, u.col_two, hi.two, v.col_two, mid_fixed hi,
      cut_fixed, cut_fixed, show wt 2 2 = 1 by decide]
    simp only [other (by decide : 1 ≤ 2), ite_false, union_empty]
    exact singles hi hx (.inr ⟨rfl, rfl⟩)
  · rw [e.col_three, u.col_three, hi.hi, v.col_three, cut_fixed, cut_fixed,
      show wt 2 3 = 2 by decide]
    simp only [other (by decide : 1 ≤ 3), ite_false, union_empty]
    exact double hx

theorem fringe_iff {r : ℕ} (hr : r < 2^2) :
    2^2*y+r ∈ fringe p ↔ y ∈ expand (belt p) 0 ∧ r = 2 := by
  rw [fringe, mem_image, expand, mem_image]
  constructor
  · rintro ⟨z, hz, he⟩
    exact ⟨⟨z, hz, by omega⟩, by omega⟩
  · rintro ⟨⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, by omega⟩

theorem fringe_bound (p : ℕ) : fringe p ⊆ range (2^((2+(2*p+1))+2)) := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
  have hx' := mem_range.mp (mem_filter.mp hx).1
  rw [mem_range, pow_add, pow_add, pow_succ]
  omega

end ZeroAux

open ZeroAux in
theorem zero_section {p : ℕ} (hp : 7 ≤ p) {P : Rows} {R : Words} (hi : Inner p P R) :
    ∃ E, RowBound (2*p+3) E ∧ MatchAt (2*p+3) (negAt (2^(2*p+3))) E ∧
      viewRows (2*p+3) E = ball (2+(2*p+3)) p ∪ fringe p := by
  have _ := hp
  let m := 2*p+1
  let D := ball m ((p : ℤ)-2)
  let A := ball m ((p : ℤ)-1)
  let V := ball m ((p : ℤ)-3)
  let E := board D D D D
  let U := board (topCol p) A (midCol p R) V
  let W := board (topCol p) (midCol p R) A V
  have hv := valid (D := D) (U := topCol p) (A := A) (B := midCol p R) (V := V)
    hi.bound hi.paired
  refine ⟨quad m E U P W, hv.1, hv.2, ?_⟩
  change viewRows (m+2) _ = ball (2+(m+2)) _ ∪ _
  rw [viewRows, pack_quad, ← Nat.add_assoc]
  apply pack_ext_bounded (sortBits_range _ _)
    (union_subset (filter_subset _ _) (fringe_bound p))
  intro r hr y hy
  rw [sortBits_pack hr, profiled hi hy, mem_union, mem_union, fringe_iff hr]
  simp only [m, ball, mem_filter, mem_range, hr, pack_lt hr, hy, true_and, wt_pack hr hy]
  by_cases h : y ∈ expand (belt p) 0 <;> simp only [h, ite_true, ite_false, mem_singleton,
    notMem_empty, false_and, true_and, or_false] <;> omega

end HT01
