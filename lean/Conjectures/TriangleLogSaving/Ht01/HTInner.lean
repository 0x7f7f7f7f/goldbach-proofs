import Mathlib
import Conjectures.TriangleLogSaving.Ht01.HTInnerSpec

open Finset
open scoped Classical

/-! The inner section at residue two, after undoing the low-bit conjugation. -/

namespace HT01

open Finset BinaryTiles

variable {p r s n x : ℕ} {A B : Words}

/-- The three even branches use thresholds zero, two and four respectively. -/
private def innerBase (p r : ℕ) : Words :=
  (range (2^(2*p))).filter fun x =>
    (wt (2*p) x : ℤ) ≤ (p : ℤ)-1 ∧ (r : ℤ) ≤ height (2*p) x

/-- All the odd branches gain this same set of previously empty rows. -/
private def innerExtra (p : ℕ) : Words :=
  (range (2^(2*p))).filter fun x =>
    wt (2*p) x = p ∧ 4 ≤ height (2*p) x

private def innerCol (p r : ℕ) : Words :=
  merge (innerBase p r) (innerBase p r ∪ innerExtra p)

private def innerBoard (p : ℕ) : Rows :=
  board (innerCol p 0) (innerCol p 2) (innerCol p 2) (innerCol p 4)

private theorem innerCol_mono (h : r ≤ s) : innerCol p s ⊆ innerCol p r := by
  have h' : innerBase p s ⊆ innerBase p r := by
    intro x hx
    obtain ⟨a, b, c⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨a, b, by omega⟩
  exact union_subset_union (image_subset_image h')
    (image_subset_image (union_subset_union h' (Subset.refl _)))

private theorem inner_nested (p : ℕ) :
    Nested (2*p+1) (innerCol p 0) (innerCol p 2) (innerCol p 2) (innerCol p 4) := by
  refine ⟨?_, innerCol_mono (by decide), innerCol_mono (by decide),
    innerCol_mono (by decide), innerCol_mono (by decide)⟩
  have hu : innerBase p 0 ⊆ range (2^(2*p)) := filter_subset _ _
  have ht : innerExtra p ⊆ range (2^(2*p)) := filter_subset _ _
  exact union_subset (expand_range hu (by decide : 0 < 2))
    (expand_range (union_subset hu ht) (by decide : 1 < 2))

private theorem inner_tag (p x : ℕ) :
    tag4 (innerBoard p (2*x+1)) = tag4 (innerBoard p (2*x)) := by
  have e {U V : Words} : 2*x ∈ merge U V ↔ x ∈ U := mem_merge_zero
  simp only [innerBoard, tag4, board_card, innerCol, e, mem_merge_one, mem_union]
  by_cases ht : x ∈ innerExtra p
  · have hv (r : ℕ) : x ∉ innerBase p r := by
      intro hx
      have hw := (mem_filter.mp ht).2.1
      have hl := (mem_filter.mp hx).2.1
      omega
    simp [ht, hv]
  · simp [ht]

private theorem inner_firstFlip (p x : ℕ) :
    tag4 (innerBoard p (firstFlip x)) = tag4 (innerBoard p x) := by
  obtain ⟨u, rfl | rfl⟩ : ∃ u, x = 2*u ∨ x = 2*u+1 := ⟨x/2, by omega⟩
  · rw [firstFlip_even, inner_tag]
  · rw [firstFlip_odd, inner_tag]

private theorem inner_col_transport (p i : ℕ) :
    sortBits (2*p+1) (col (2*p+1) 2 i (fun x => innerBoard p (innerConj (2*p) x))) =
      sortBits (2*p+1) (col (2*p+1) 2 i (innerBoard p)) := by
  rw [(tree_innerConj (2*p)).col_pull]
  exact (tree_innerConj (2*p)).pull_sort (filter_subset _ _)

private theorem inner_formula {Y : Words} {j : ℤ} (hj : (p : ℤ)-1-r = j)
    (h : sortBits (2*p) (innerBase p r ∪ innerExtra p) = Y)
    (hs : ball (2*p) j ⊆ Y) :
    sortBits (2*p+1) (innerCol p r) = merge Y (ball (2*p) j) := by
  have h₀ : sortBits (2*p) (innerBase p r) = ball (2*p) ((p : ℤ)-1-r) :=
    front_sort (n := 2*p) (t := r) (b := (p : ℤ)-1) (by omega)
  rw [innerCol, sortBits_merge, h, h₀, hj, union_eq_right.mpr hs, inter_eq_left.mpr hs]

private theorem inner_zero (p : ℕ) : sortBits (2*p+1) (innerCol p 0) =
    ball (2*p+1) p \ expand (belt p) 0 := by
  have he : innerBase p 0 ∪ innerExtra p = ball (2*p) p \ belt p := by
    ext x
    have := height_nonneg (2*p) x
    simp only [innerBase, innerExtra, ball, belt, mem_sdiff, mem_union, mem_filter, mem_range]
    omega
  have hs : ball (2*p) ((p : ℤ)-1) ⊆ ball (2*p) p \ belt p := by
    intro x hx
    simp only [ball, belt, mem_sdiff, mem_filter, mem_range] at hx ⊢
    omega
  have h : sortBits (2*p) (innerBase p 0 ∪ innerExtra p) = ball (2*p) p \ belt p := by
    rw [he]
    exact sortBits_single_layer (p : ℤ) hs sdiff_subset
  have hem : expand (belt p) 0 = merge (belt p) ∅ := by simp [merge, expand]
  rw [inner_formula (by omega) h hs, hem]
  ext x
  obtain ⟨u, rfl | rfl⟩ : ∃ u, x = 2*u+0 ∨ x = 2*u+1 := ⟨x/2, by omega⟩
  · rw [mem_merge_zero, mem_sdiff, mem_sdiff, mem_ball_even, mem_merge_zero]
  · rw [mem_merge_one, mem_sdiff, mem_ball_odd, mem_merge_one]
    simp

private theorem inner_four (p : ℕ) :
    sortBits (2*p+1) (innerCol p 4) = ball (2*p+1) ((p : ℤ)-4) := by
  have he : innerBase p 4 ∪ innerExtra p =
      (range (2^(2*p))).filter fun x =>
        (wt (2*p) x : ℤ) ≤ p ∧ ((4 : ℕ) : ℤ) ≤ height (2*p) x := by
    ext x
    simp only [innerBase, innerExtra, mem_union, mem_filter, mem_range]
    omega
  have h : sortBits (2*p) (innerBase p 4 ∪ innerExtra p) = ball (2*p) ((p : ℤ)-4) := by
    rw [he]
    exact front_sort (n := 2*p) (t := 4) (b := p) (by omega)
  have hs : ball (2*p) ((p : ℤ)-4-1) ⊆ ball (2*p) ((p : ℤ)-4) := by
    intro x hx
    simp only [ball, mem_filter, mem_range] at hx ⊢
    omega
  rw [inner_formula (by omega) h hs]
  ext x
  obtain ⟨u, rfl | rfl⟩ : ∃ u, x = 2*u+0 ∨ x = 2*u+1 := ⟨x/2, by omega⟩
  · rw [mem_merge_zero, mem_ball_even]
  · rw [mem_merge_one, mem_ball_odd]

private theorem inner_two (p : ℕ) :
    ball (2*p+1) ((p : ℤ)-3) ⊆ sortBits (2*p+1) (innerCol p 2) ∧
      sortBits (2*p+1) (innerCol p 2) ⊆ ball (2*p+1) ((p : ℤ)-2) := by
  have h₀ : innerExtra p ⊆ range (2^(2*p)) := filter_subset _ _
  have hw : ∀ x ∈ innerExtra p, (wt (2*p) (front (2*p) 2 x) : ℤ) = (p : ℤ)-2 := by
    intro x hx
    obtain ⟨_, h, d⟩ := mem_filter.mp hx
    rw [wt_front, ite_eq_left (by omega), h]
    norm_num
  have he : innerBase p 2 = pull (2*p) (front (2*p) 2) (ball (2*p) ((p : ℤ)-3)) := by
    rw [show (p : ℤ)-3 = (p : ℤ)-1-((2 : ℕ) : ℤ) by omega,
      front_ball (n := 2*p) (t := 2) (b := (p : ℤ)-1) (by omega)]
    rfl
  have h : sortBits (2*p) (innerBase p 2 ∪ innerExtra p) =
      ball (2*p) ((p : ℤ)-3) ∪ (innerExtra p).image (front (2*p) 2) := by
    rw [he]
    apply (tree_front (2*p) 2).sort_layer h₀
    intro x hx
    rw [hw x hx]
    omega
  rw [inner_formula (j := (p : ℤ)-3) (by omega) h subset_union_left]
  constructor
  · intro x hx
    obtain ⟨u, rfl | rfl⟩ : ∃ u, x = 2*u+0 ∨ x = 2*u+1 := ⟨x/2, by omega⟩
    · rw [mem_merge_zero, mem_union]
      exact Or.inl (mem_ball_even.mp hx)
    · rw [mem_merge_one]
      rw [mem_ball_odd] at hx
      simp only [ball, mem_filter, mem_range] at hx ⊢
      omega
  · intro x hx
    obtain ⟨u, rfl | rfl⟩ : ∃ u, x = 2*u+0 ∨ x = 2*u+1 := ⟨x/2, by omega⟩
    · rw [mem_ball_even]
      rw [mem_merge_zero, mem_union] at hx
      rcases hx with h | h
      · simp only [ball, mem_filter, mem_range] at h ⊢
        omega
      · obtain ⟨v, hv, rfl⟩ := mem_image.mp h
        exact mem_filter.mpr ⟨mem_range.mpr ((tree_front (2*p) 2).maps (mem_range.mp (h₀ hv))),
          (hw v hv).le⟩
    · rw [mem_ball_odd, show (p : ℤ)-2-1 = (p : ℤ)-3 by omega]
      exact mem_merge_one.mp hx

theorem inner_section {p : ℕ} (hp : 7 ≤ p) : ∃ P R, Inner p P R := by
  obtain ⟨lo, hi⟩ := inner_two p
  let R := (sortBits (2*p+1) (innerCol p 2)).filter fun x => wt (2*p+1) x = p-2
  have eq : sortBits (2*p+1) (innerCol p 2) = ball (2*p+1) ((p : ℤ)-3) ∪ R := by
    ext x
    rw [mem_union]
    constructor
    · intro hx
      obtain ⟨hb, hw⟩ := mem_filter.mp (hi hx)
      by_cases h : (wt (2*p+1) x : ℤ) ≤ (p : ℤ)-3
      · exact Or.inl (mem_filter.mpr ⟨hb, h⟩)
      · exact Or.inr (mem_filter.mpr ⟨hx, by omega⟩)
    · rintro (h | h)
      · exact lo h
      · exact (mem_filter.mp h).1
  have hn := inner_nested p
  refine ⟨fun x => innerBoard p (innerConj (2*p) x), R, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact board_bound (2*p+1) _ _ _ _ _ ((tree_innerConj (2*p)).maps hx)
  · intro x hx
    simp only [innerConj_rev hx, inner_firstFlip]
  · intro x hx
    obtain ⟨hx, hw⟩ := mem_filter.mp hx
    exact ⟨mem_range.mp (sortBits_range _ _ hx), by rw [hw]; omega⟩
  · rw [inner_col_transport, innerBoard, hn.col_zero, inner_zero]
  · rw [inner_col_transport, innerBoard, hn.col_one, eq]
  · rw [inner_col_transport, innerBoard, hn.col_two, eq]
  · rw [inner_col_transport, innerBoard, hn.col_three, inner_four]

end HT01
