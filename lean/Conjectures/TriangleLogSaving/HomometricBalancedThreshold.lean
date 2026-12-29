import Mathlib
import Conjectures.TriangleLogSaving.Ht01

/-!
# Homometric hosts at the balanced tiling threshold

The starting point is the author's earlier HT01 construction, together
with energy and duality arguments from HomometricFactorizationSpectrum.
The new construction covers every dimension. In particular, at powers
of two a distinguished vacancy changes the two comparison panels and
a fixed row in the reflection. For sharpness, equality in the extremal
bound fixes the entire profile of a host without a tiling pair. A
two-position energy test then rules out the small dimensions.
-/

/-! A shifted split of the central strip. Both colours use the same holes.
The first sorted panel has one more vacancy. -/
namespace HT01.Sharp

open Finset

structure Shift (p v : ℕ) (B S₀ S₁ : Words) : Prop where
  holes : ∀ x ∈ B, x < 2^(2*p) ∧ wt (2*p) x + 1 = p
  special : v ∈ B
  dis : Disjoint S₀ S₁
  union : S₀ ∪ S₁ = belt p
  fill₀ : sortBits (2*p) ((ball (2*p) ((p : ℤ)-1) \ B) ∪ S₀) =
    (ball (2*p) ((p : ℤ)-1)).erase v
  fill₁ : sortBits (2*p) ((ball (2*p) ((p : ℤ)-1) \ B) ∪ S₁) =
    ball (2*p) ((p : ℤ)-1)

def augmented (p v : ℕ) : Words := insert (8*v+3) (fringe p)

end HT01.Sharp

/-! The ordinary lift works for every positive p once the pairing is given.
The private column construction is reproduced from HTInner. The remaining
sections use the public column and frame lemmas of HTZero, HTPaired and HTGlued.
-/
namespace HT01.Sharp

open Finset BinaryTiles
open scoped Classical

variable {p r s : ℕ}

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

/-- The residual is the part of the middle column strictly above rank p-3.
Using integer bounds for both ends also works when p = 1 and this part is empty. -/
theorem inner_all {p : ℕ} (hp : 1 ≤ p) : ∃ P R, Inner p P R := by
  have _ := hp  -- Only the central section needs this lower bound.
  obtain ⟨lo, hi⟩ := inner_two p
  let R := sortBits (2*p+1) (innerCol p 2) \ ball (2*p+1) ((p : ℤ)-3)
  have eq : sortBits (2*p+1) (innerCol p 2) = ball (2*p+1) ((p : ℤ)-3) ∪ R :=
    (union_sdiff_of_subset lo).symm
  have hn := inner_nested p
  refine ⟨fun x => innerBoard p (innerConj (2*p) x), R, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact board_bound (2*p+1) _ _ _ _ _ ((tree_innerConj (2*p)).maps hx)
  · intro x hx
    simp only [innerConj_rev hx, inner_firstFlip]
  · intro x hx
    obtain ⟨hx, hlow⟩ := mem_sdiff.mp hx
    have hhigh := hi hx
    simp only [ball, mem_filter, mem_range] at hhigh hlow
    omega
  · rw [inner_col_transport, innerBoard, hn.col_zero, inner_zero]
  · rw [inner_col_transport, innerBoard, hn.col_one, eq]
  · rw [inner_col_transport, innerBoard, hn.col_two, eq]
  · rw [inner_col_transport, innerBoard, hn.col_three, inner_four]

open ZeroAux in
private theorem zero_of_inner {p : ℕ} {P : Rows} {R : Words} (hi : Inner p P R) :
    ∃ E, RowBound (2*p+3) E ∧ MatchAt (2*p+3) (negAt (2^(2*p+3))) E ∧
      viewRows (2*p+3) E = ball (2+(2*p+3)) p ∪ fringe p := by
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

open Paired in
private theorem panels_of_pairing {p : ℕ} {B S₀ S₁ : Words} (h : Pairing p B S₀ S₁) :
    ∃ U V : Rows, RowBound (2*p+3) U ∧ RowBound (2*p+3) V ∧
      (∀ x < 2^(2*p+3), tag4 (U x) = tag4 (V x)) ∧
      viewRows (2*p+3) U ∪ viewRows (2*p+3) V = ball (2+(2*p+3)) ((p : ℤ)+1) ∧
      viewRows (2*p+3) U ∩ viewRows (2*p+3) V = ball (2+(2*p+3)) ((p : ℤ)+1) \ fringe p := by
  have t₀ : S₀ ⊆ belt p := h.union ▸ subset_union_left
  have t₁ : S₁ ⊆ belt p := h.union ▸ subset_union_right
  refine ⟨panel p B S₀, panel p B S₁, board_bound _ _ _ _ _, board_bound _ _ _ _ _,
    fun x _ => (panel_tag t₀ B x).trans (panel_tag t₁ B x).symm, ?_⟩
  rw [panel_profile t₀ h.fill₀, panel_profile t₁ h.fill₁]
  have split : marked S₀ ∪ marked S₁ = fringe p := by
    rw [marked, marked, ← image_union, h.union]
    rfl
  have sep : Disjoint (marked S₀) (marked S₁) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, e⟩ := mem_image.mp hy
    exact disjoint_left.mp h.dis ha ((show b = a by omega) ▸ hb)
  constructor
  · ext x
    have hu : x ∈ fringe p ↔ x ∈ marked S₀ ∨ x ∈ marked S₁ := by rw [← split, mem_union]
    have hb : x ∈ fringe p → x ∈ ball (2+(2*p+3)) ((p : ℤ)+1) := fun hx => fringe_whole p hx
    simp only [mem_union, mem_sdiff]
    tauto
  · ext x
    have hd : x ∈ marked S₀ → x ∉ marked S₁ := fun hx => disjoint_left.mp sep hx
    simp only [mem_inter, mem_union]
    tauto

/-- The central section requires only the positivity of p. -/
theorem trial_from_pairing {p : ℕ} (hp : 1 ≤ p) {B S₀ S₁ : Words}
    (h : Pairing p B S₀ S₁) : Trial (p+4) := by
  obtain ⟨Q,R,hi⟩ := inner_all hp
  obtain ⟨E,eb,em,eprof⟩ := zero_of_inner hi
  obtain ⟨U,V,ub,vb,uv,either,both⟩ := panels_of_pairing h
  obtain ⟨P,pb,pm,pprof,gain⟩ := central_rows hp
  have fe : Frame (2*p+3) (p+2) E U P V (fringe p) := by
    refine ⟨eb,ub,pb,vb,em,pm,uv,?_,?_,?_,?_,?_,gain⟩
    · intro y hy
      obtain ⟨a,b⟩ := fringe_layer hy
      exact ⟨a,by omega⟩
    · rw [show ((p+2 : ℕ) : ℤ)-2 = p by omega]
      exact eprof
    · rw [show ((p+2 : ℕ) : ℤ) = (p : ℤ)+2 by omega]
      exact pprof
    · rw [show ((p+2 : ℕ) : ℤ)-1 = (p : ℤ)+1 by omega]
      exact either
    · rw [show ((p+2 : ℕ) : ℤ)-1 = (p : ℤ)+1 by omega]
      exact both
  exact trial_of_frame (by omega) (by omega) fe

end HT01.Sharp

/-! Extend the zero section of HT01.HTZero by one high singleton. -/
namespace HT01.Sharp

open Finset BinaryTiles ZeroAux

namespace ZeroShift

variable {n m p t x y : ℕ} {D R : Words} {P E : Rows} {f : ℕ → ℕ}

/-- Flip the digits selected by the target, starting at the low digit. -/
private theorem place_zero (ht : t < 2^n) : ∃ f, Tree n f ∧ f 0 = t := by
  induction n generalizing t with
  | zero =>
    rw [pow_zero] at ht
    exact ⟨id, tree_id _, show 0 = t by omega⟩
  | succ n ih =>
    rw [pow_succ] at ht
    obtain ⟨g, hg, hg₀⟩ := ih (t := t/2) (by omega)
    let f (x : ℕ) := 2 * g (x/2) + if x % 2 = 0 then t % 2 else 1 - t % 2
    refine ⟨f, .step (Nat.mod_lt t (by decide : 0 < 2)) hg hg ?_ ?_, ?_⟩
    · intro x _
      rw [show f (2*x) = 2*g (2*x/2) + t % 2 by simp [f], show 2*x/2 = x by omega]
    · intro x _
      simp only [f, show (2*x+1) % 2 = 1 by omega, show (2*x+1)/2 = x by omega]
      rfl
    · simp only [f, Nat.zero_div, Nat.zero_mod, ite_true, hg₀]
      omega

/-- The new singleton is at physical label zero. Every other row is
empty or full, so the sizes of incomplete rows still agree under negation. -/
private theorem moved_match (hf : Tree m f) (hf₀ : f 0 = t) (D : Words) :
    MatchAt m (negAt (2^m)) (fun x => board (insert t D) D D D (f x)) := by
  have full (x : ℕ) (hx : x < 2^m) (hne : x ≠ 0) :
      tag4 (board (insert t D) D D D (f x)) = 0 := by
    have hn : f x ≠ t := fun e => hne (hf.injective hx (by positivity) (e.trans hf₀.symm))
    rw [tag4, board_card]
    simp only [mem_insert, hn, false_or]
    split <;> decide
  intro x hx
  by_cases h : x = 0
  · simp [h, negAt]
  have hn : negAt (2^m) x ≠ 0 := by
    intro e
    have := negAt_twice hx
    rw [e, show negAt (2^m) 0 = 0 by simp [negAt]] at this
    omega
  exact (full _ ((tree_neg m).maps hx) hn).trans (full _ hx h).symm

/-- Reuse the other three sections without changing their matching. -/
private theorem replace_zero {F U W : Rows}
    (hb : RowBound m E) (hm : MatchAt m (negAt (2^m)) E)
    (h : RowBound (m+2) (quad m F U P W) ∧
      MatchAt (m+2) (negAt (2^(m+2))) (quad m F U P W)) :
    RowBound (m+2) (quad m E U P W) ∧
      MatchAt (m+2) (negAt (2^(m+2))) (quad m E U P W) := by
  constructor
  · intro r hr
    have q := h.1 r hr
    obtain ⟨x, hx, i, hi, rfl⟩ := slice_cases hr
    rw [quad_at hi] at q ⊢
    interval_cases i
    · exact hb x hx
    all_goals exact q
  · intro r hr
    have q := h.2 r hr
    obtain ⟨x, hx, i, hi, rfl⟩ := slice_cases hr
    rw [quad_at hi] at q ⊢
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [slice_neg_zero hx, quad_at (by decide : 0 < 4)]
      exact hm x hx
    rw [slice_neg_pos hx hpos hi, quad_at (by omega : 4-i < 4)] at q ⊢
    interval_cases i <;> exact q

/-- In the sorted first section the empty high mask alone gains a point. -/
private theorem moved_cols (hf : Tree m f) (ht : t < 2^m)
    {j : ℤ} (hw : (wt m t : ℤ) = j+1) {i : ℕ} (hi : i < 4) :
    let D := ball m j
    sortBits m (col m 2 i (fun x => board (insert t D) D D D (f x))) =
      (if i = 0 then insert t D else D) := by
  let D := ball m j
  have h : Nested m (insert t D) D D D :=
    ⟨insert_subset (mem_range.mpr ht) (filter_subset _ _), subset_insert _ _,
      subset_insert _ _, Subset.refl _, Subset.refl _⟩
  have fixed : sortBits m (insert t D) = insert t D := by
    apply sortBits_single_layer (j+1)
    · rw [add_sub_cancel_right]
      exact subset_insert _ _
    · exact insert_subset (mem_filter.mpr ⟨mem_range.mpr ht, hw.le⟩) (cut_mono (by omega))
  change sortBits m (col m 2 i (fun x => board (insert t D) D D D (f x))) =
    if i = 0 then insert t D else D
  have a : col m 2 i (board (insert t D) D D D) ⊆ range (2^m) := filter_subset _ _
  rw [hf.col_pull, hf.pull_sort a]
  interval_cases i
  · rw [h.col_zero, fixed, ite_eq_left rfl]
  · rw [h.col_one, cut_fixed]
    rfl
  · rw [h.col_two, cut_fixed]
    rfl
  · rw [h.col_three, cut_fixed]
    rfl

/-- Away from the new point, all four sections still show their old bits. -/
private theorem unchanged {U W : Rows} {j : ℤ}
    (he : ∀ i < 4, sortBits m (col m 2 i E) =
      if i = 0 then insert t (ball m j) else ball m j)
    (hy : y < 2^(2+m)) (hne : y ≠ t) :
    let D := ball m j
    col 2 (2+m) y (fun i => pack m (four m E U P W i)) =
      col 2 (2+m) y (fun i => pack m (four m (board D D D D) U P W i)) := by
  let D := ball m j
  have h : Nested m D D D D := ⟨filter_subset _ _, Subset.refl _, Subset.refl _,
    Subset.refl _, Subset.refl _⟩
  have hp : 0 < 2^m := by positivity
  rw [pow_add] at hy
  obtain ⟨i, hi, x, hx, rfl⟩ : ∃ i < 4, ∃ x < 2^m, y = 2^m*i+x :=
    ⟨y/2^m, (Nat.div_lt_iff_lt_mul hp).mpr hy, y % 2^m, Nat.mod_lt _ hp,
      (Nat.div_add_mod _ _).symm⟩
  have eq : x ∈ sortBits m (col m 2 i E) ↔
      x ∈ sortBits m (col m 2 i (board D D D D)) := by
    rw [he i hi]
    interval_cases i
    · simp only [mul_zero, zero_add] at hne
      rw [h.col_zero, cut_fixed, ite_eq_left rfl, mem_insert, or_iff_right hne]
    · rw [h.col_one, cut_fixed]
      rfl
    · rw [h.col_two, cut_fixed]
      rfl
    · rw [h.col_three, cut_fixed]
      rfl
  dsimp only
  rw [column _ _ _ _ _ hx, column _ _ _ _ _ hx]
  ext z
  simp only [board_mem, eq, D]

end ZeroShift

open ZeroShift

/-- Give the lower panel a single extra high singleton at a physical
fixed point. Its sorted profile acquires the mask with both low bits set. -/
theorem shifted_zero {p v : ℕ} (hp : 1 ≤ p) (hv : v < 2^(2*p)) (hw : wt (2*p) v + 1 = p)
    {P : Rows} {R : Words} (hi : Inner p P R) :
    ∃ E, RowBound (2*p+3) E ∧ MatchAt (2*p+3) (negAt (2^(2*p+3))) E ∧
      viewRows (2*p+3) E = ball (2+(2*p+3)) p ∪ augmented p v := by
  let m := 2*p+1
  let t := 2*v
  let D := ball m ((p : ℤ)-2)
  let A := ball m ((p : ℤ)-1)
  let V := ball m ((p : ℤ)-3)
  let U := board (topCol p) A (midCol p R) V
  let W := board (topCol p) (midCol p R) A V
  have ht : t < 2^m := by unfold t m; rw [pow_succ]; omega
  have ht' : (wt m t : ℤ) = p - 1 := by
    change (wt (2*p+1) (2*v+0) : ℤ) = p - 1
    rw [wt_even, show wt (2*p) v = p-1 by omega, Nat.cast_sub hp, Nat.cast_one]
  obtain ⟨f, hf, hf₀⟩ := place_zero ht
  let E := fun x => board (insert t D) D D D (f x)
  have eb : RowBound m E := fun x hx => board_bound m _ _ _ _ _ (hf.maps hx)
  have em := moved_match hf hf₀ D
  have ec (i : ℕ) (h : i < 4) :
      sortBits m (col m 2 i E) = if i = 0 then insert t D else D :=
    moved_cols hf ht (j := (p : ℤ)-2) (by omega) h
  have valid' := replace_zero eb em
    (valid (D := D) (U := topCol p) (A := A) (B := midCol p R) (V := V)
      hi.bound hi.paired)
  refine ⟨quad m E U P W, valid'.1, valid'.2, ?_⟩
  change viewRows (m+2) _ = ball (2+(m+2)) _ ∪ _
  rw [viewRows, pack_quad, ← Nat.add_assoc]
  have hab : augmented p v ⊆ range (2^(2+m+2)) := by
    apply insert_subset _ (fringe_bound p)
    rw [mem_range, pow_add, pow_add]
    unfold t at ht
    omega
  apply pack_ext_bounded (sortBits_range _ _) (union_subset (filter_subset _ _) hab)
  intro r hr y hy
  rw [sortBits_pack hr, mem_union, augmented, mem_insert, fringe_iff hr]
  have spot : 2^2*y+r = 8*v+3 ↔ y = t ∧ r = 3 := by unfold t; omega
  rw [spot]
  by_cases key : y = t
  · subst y
    have u := odd_nested hi
    have w : Nested m (topCol p) (midCol p R) A V :=
      ⟨u.bound, u.bu, u.au, u.vb, u.va⟩
    have low : t ∈ A := mem_filter.mpr ⟨mem_range.mpr ht, ht'.le⟩
    have top : t ∈ topCol p := mem_union.mpr (.inl low)
    have middle : t ∈ ball m p \ expand (belt p) 0 := by
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ht, by omega⟩, fun h => ?_⟩
      have q : wt m t = p := (exceptional_rank h).2
      omega
    have whole : col 2 (2+m) t (fun i => pack m (four m E U P W i)) = range 4 := by
      have e := column E U P W 0 ht
      simp only [mul_zero, zero_add] at e
      rw [e, ec 0 (by decide), ite_eq_left rfl, u.col_zero, hi.lo, w.col_zero, top_fixed]
      change board (insert t D) (topCol p) (ball m p \ expand (belt p) 0) (topCol p) t = _
      simp only [board, mem_insert_self, top, middle, ite_true]
      decide +kernel
    rw [whole, show sortBits 2 (range 4) = range 4 by decide +kernel]
    refine iff_of_true (mem_range.mpr hr) ?_
    by_cases he : r = 3
    · exact .inr (.inl ⟨rfl, he⟩)
    refine Or.inl (mem_filter.mpr ⟨mem_range.mpr ((pack_lt hr).mpr hy), ?_⟩)
    have hw' : wt 2 r ≤ 1 := by interval_cases r <;> first | decide | contradiction
    have ha := wt_pack ht (by decide : 0 < 2^2)
    simp only [mul_zero, zero_add, show wt 2 0 = 0 by decide] at ha
    rw [wt_pack hr hy, ha]
    omega
  · rw [unchanged ec hy key, profiled hi hy, mem_union]
    simp only [m, key, false_and, false_or, ball, mem_filter, mem_range, hr, pack_lt hr, hy,
      true_and, wt_pack hr hy]
    by_cases h : y ∈ expand (belt p) 0 <;> simp only [h, ite_true, ite_false, mem_singleton,
      notMem_empty, false_and, true_and, or_false] <;> omega

end HT01.Sharp

/-! The two panels with a distinguished vacancy.
Move the double mask on the entire second-to-last layer. -/
namespace HT01.Sharp

open Finset HT01.Paired
open scoped Classical

variable {p v d i x y : ℕ} {B T X : Words} {b : Bool}

def fee (d : ℕ) (b : Bool) (i : ℕ) : ℕ :=
  if i = 1 then 1+d else
  if i = 2 then (if b then 2-d else 1-d) else
  if i = 3 then (if b then 1-d else 2-d) else cost d i

def prices (d : ℕ) (b : Bool) (j : ℤ) :=
  (range 8).filter fun i => (fee d b i : ℤ) ≤ j

lemma fee_top (hd : d ≤ 1) (hi : i < 2^3) : fee d b i ≤ 3 ∧ wt 3 i ≤ 3 := by
  change i < 8 at hi
  interval_cases d <;> cases b <;> interval_cases i <;> decide

lemma fee_sort (hd : d ≤ 1) (j : ℤ) :
    sortBits 3 (prices d b j) = ball 3 j := by
  by_cases h : j < 0 ∨ 3 ≤ j
  · have hs : prices d b j = ball 3 j := by
      ext i
      simp only [prices, ball, mem_filter, mem_range]
      change (i < 2^3 ∧ _) ↔ _
      exact and_congr_right fun hi => by have := fee_top (b := b) hd hi; omega
    rw [hs, ball_fixed]
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  interval_cases d <;> cases b <;> rcases hj with rfl|rfl|rfl <;> decide +kernel

def mark (v : ℕ) (T : Words) (b : Bool) : Words :=
  if b then insert (8*v+3) (marked T) else marked T

def floorSet (p v : ℕ) : Words :=
  ball (2*p+3) ((p : ℤ)+1) \ augmented p v

def piece (p d : ℕ) (B : Words) (i : ℕ) : Words :=
  if i = 2 then ball (2*p) ((p : ℤ)-1) \ B
  else ball (2*p) ((p : ℤ)-d-fee d false i)

def strip (p d : ℕ) (B : Words) : Words := pack 3 (piece p d B)

def hats (p v d : ℕ) (B T : Words) (b : Bool) (i : ℕ) : Words :=
  if i = 2 then (ball (2*p) ((p : ℤ)-1) \ B) ∪ T
  else if i = 3 ∧ b then insert v (piece p d B 3)
  else piece p d B i

def surface (p v : ℕ) (B T : Words) (b : Bool) : Rows :=
  board (floorSet p v ∪ mark v T b) (strip p 0 B ∪ mark v T b)
    (strip p 0 B ∪ mark v T b) (strip p 1 B ∪ mark v T b)

def filled (p v : ℕ) (B T : Words) (b : Bool) : Prop :=
  sortBits (2*p) ((ball (2*p) ((p : ℤ)-1) \ B) ∪ T) =
    if b then (ball (2*p) ((p : ℤ)-1)).erase v else ball (2*p) ((p : ℤ)-1)

lemma on_mark (hi : i < 2^3) :
    2^3*y+i ∈ mark v T b ↔ (i = 3 ∧ b ∧ y = v) ∨ (i = 2 ∧ y ∈ T) := by
  cases b
  · simpa [mark] using (marked_mem (T := T) (y := y) hi)
  · simp only [mark, ite_true, mem_insert, marked_mem hi, true_and]
    have : 2^3*y+i = 8*v+3 ↔ i = 3 ∧ y = v := by omega
    rw [this]

lemma strip_eq (p v d : ℕ) (B T : Words) (b : Bool) :
    strip p d B ∪ mark v T b = pack 3 (hats p v d B T b) := by
  have aux (y i : ℕ) (hi : i < 2^3) :
      2^3*y+i ∈ strip p d B ∪ mark v T b ↔ 2^3*y+i ∈ pack 3 (hats p v d B T b) := by
    rw [mem_union,strip,pack_mem hi,on_mark hi,pack_mem hi,hats]
    by_cases he : i = 2
    · simp [he,piece]
    by_cases hf : i = 3
    · subst i
      cases b <;> simp [or_comm]
    simp [he,hf]
  ext x
  rw [← Nat.div_add_mod x (2^3)]
  exact aux _ _ (Nat.mod_lt _ (by decide))

lemma cell_three (hd : d ≤ 1) (p : ℕ) (B : Words) :
    piece p d B 3 = ball (2*p) ((p : ℤ)-2) := by
  simp only [piece, fee]
  norm_num
  congr 1
  omega

lemma add_fixed (hv : v < 2^(2*p)) (hw : wt (2*p) v + 1 = p) :
    sortBits (2*p) (insert v (ball (2*p) ((p : ℤ)-2))) =
      insert v (ball (2*p) ((p : ℤ)-2)) := by
  apply sortBits_single_layer ((p : ℤ)-1) _ (insert_subset
    (mem_filter.mpr ⟨mem_range.mpr hv,by omega⟩) (ball_le (by omega)))
  rw [show (p : ℤ)-1-1 = p-2 by omega]
  exact subset_insert _ _

lemma hats_fee (hd : d ≤ 1) (hv : v < 2^(2*p)) (hw : wt (2*p) v + 1 = p)
    (hf : filled p v B T b) (hy : y < 2^(2*p)) (i : ℕ) :
    y ∈ sortBits (2*p) (hats p v d B T b i) ↔
    (fee d (b && decide (y = v)) i : ℤ) ≤ (p : ℤ)-d-wt (2*p) y := by
  unfold filled at hf
  by_cases h₂ : i = 2
  · subst i
    rw [hats, ite_eq_left rfl,hf]
    cases b <;> by_cases h : y = v <;>
      simp [h,fee,mem_erase,ball,hy,hv] <;> omega
  rw [hats,ite_eq_right h₂]
  by_cases h₃ : i = 3
  · subst i
    cases b
    · rw [ite_eq_right (by simp), cell_three hd, ball_fixed]
      simp [fee,ball,hy]
      omega
    · rw [ite_eq_left ⟨rfl,rfl⟩,cell_three hd,add_fixed hv hw]
      by_cases h : y = v <;> simp [h,fee,ball,hy,hv] <;> omega
  rw [ite_eq_right (fun h => h₃ h.1), piece, ite_eq_right h₂, ball_fixed]
  simp [ball,hy,fee,h₂,h₃]
  omega

theorem strip_sort (hd : d ≤ 1) (hv : v < 2^(2*p)) (hw : wt (2*p) v + 1 = p)
    (hf : filled p v B T b) :
    sortBits (2*p+3) (strip p d B ∪ mark v T b) = ball (2*p+3) ((p : ℤ)-d) := by
  rw [strip_eq]
  apply sortBits_pack_ball
  intro y hy
  have h := fee_sort (b := b && decide (y = v)) hd ((p : ℤ)-d-wt (2*p) y)
  refine Eq.trans ?_ h
  congr 1
  ext i
  rw [col, prices,mem_filter,mem_filter, hats_fee hd hv hw hf hy]
  rfl

/-! Nesting and row sizes of the shifted panels. -/

private theorem surface_marks (v : ℕ) (ht : T ⊆ belt p) :
    mark v T b ⊆ augmented p v := by
  have h := (marked_sub ht).trans (subset_insert (8*v+3) (fringe p))
  cases b
  · exact h
  · exact insert_subset (mem_insert_self _ _) h

/-- The change in the three-bit costs preserves inclusion of double masks
in each singleton column. -/
private theorem surface_double (p : ℕ) (B : Words) : strip p 1 B ⊆ strip p 0 B := by
  have h (i : ℕ) (hi : i < 2^3) : piece p 1 B i ⊆ piece p 0 B i := by
    by_cases e : i = 2
    · simp only [piece, ite_eq_left e, Subset.refl]
    have hfee : fee 0 false i ≤ 1 + fee 1 false i := by
      change i < 8 at hi
      interval_cases i <;> decide
    rw [piece, piece, ite_eq_right e, ite_eq_right e]
    exact ball_le (by omega)
  intro x hx
  rw [strip, pack_div_mod] at hx ⊢
  exact h _ (Nat.mod_lt x (by decide)) hx

/-- The unmarked singleton column is below the central layer of the
augmented exceptions, including the extra word with low word three. -/
private theorem surface_below (hv : v < 2^(2*p)) (hw : wt (2*p) v + 1 = p)
    (B : Words) : strip p 0 B ⊆ floorSet p v := by
  have h (i : ℕ) (hi : i < 2^3) : piece p 0 B i ⊆ ball (2*p) ((p : ℤ)-wt 3 i) := by
    by_cases e : i = 2
    · subst i
      rw [piece, ite_eq_left rfl, show wt 3 2 = 1 by decide, Int.natCast_one]
      exact sdiff_subset
    have eq : fee 0 false i = wt 3 i := by
      change i < 8 at hi
      interval_cases i <;> decide
    rw [piece, ite_eq_right e, eq, Int.natCast_zero, sub_zero]
  intro x hx
  rw [strip, pack_div_mod] at hx
  have hi := Nat.mod_lt x (by decide : 0 < 2^3)
  have hy := h _ hi hx
  rw [ball, mem_filter, mem_range] at hy
  have low : x ∈ ball (2*p+3) (p : ℤ) := by
    rw [← Nat.div_add_mod x (2^3), ball, mem_filter, mem_range, pack_lt hi, wt_pack hi hy.1]
    exact ⟨hy.1, by omega⟩
  obtain ⟨ha, hf⟩ := mem_sdiff.mp (raw_lower p low)
  refine mem_sdiff.mpr ⟨ha, fun e => ?_⟩
  rcases mem_insert.mp e with rfl | he
  · have hl := (mem_filter.mp low).2
    change (wt (2*p+3) (2^3*v+3) : ℤ) ≤ p at hl
    rw [wt_pack (by decide : 3 < 2^3) hv, show wt 3 3 = 2 by decide] at hl
    omega
  · exact hf he

theorem surface_nested {p v : ℕ} {T : Words} {b : Bool}
    (hv : v < 2^(2*p)) (hw : wt (2*p) v + 1 = p) (ht : T ⊆ belt p) (B : Words) :
    Nested (2*p+3) (floorSet p v ∪ mark v T b) (strip p 0 B ∪ mark v T b)
      (strip p 0 B ∪ mark v T b) (strip p 1 B ∪ mark v T b) := by
  have hm : augmented p v ⊆ range (2^(2*p+3)) := by
    apply insert_subset _ (fringe_small p)
    exact mem_range.mpr ((pack_lt (by decide : 3 < 2^3)).mpr hv)
  have ha := union_subset_union (surface_below hv hw B) (Subset.refl (mark v T b))
  have hd := union_subset_union (surface_double p B) (Subset.refl (mark v T b))
  exact ⟨union_subset (sdiff_subset.trans (filter_subset _ _)) ((surface_marks v ht).trans hm),
    ha, ha, hd, hd⟩

/-- A mark changes an empty row to a full one. Both have tag zero. -/
theorem surface_tag {p v : ℕ} {T : Words} {b : Bool}
    (hv : v < 2^(2*p)) (hw : wt (2*p) v + 1 = p) (ht : T ⊆ belt p) (B : Words) (x : ℕ) :
    tag4 (surface p v B T b x) = tag4 (surface p v B ∅ false x) := by
  rw [tag4, tag4, surface, surface, board_card, board_card]
  have em : mark v ∅ false = ∅ := by simp [mark, marked]
  by_cases hx : x ∈ mark v T b
  · have hu : x ∉ floorSet p v := fun h => (mem_sdiff.mp h).2 (surface_marks v ht hx)
    have ha : x ∉ strip p 0 B := fun h => hu (surface_below hv hw B h)
    have hd : x ∉ strip p 1 B := fun h => ha (surface_double p B h)
    simp [hx, hu, ha, hd, em]
  · simp [hx, em]


lemma aug_rank (hv : v < 2^(2*p)) (hw : wt (2*p) v + 1 = p)
    (h : x ∈ augmented p v) : x < 2^(2*p+3) ∧ wt (2*p+3) x = p+1 := by
  rcases mem_insert.mp h with rfl|h
  · change 2^3*v+3 < 2^(2*p+3) ∧ wt (2*p+3) (2^3*v+3) = p+1
    rw [pack_lt (by decide : 3 < 2^3), wt_pack (by decide : 3 < 2^3) hv,
      show wt 3 3 = 2 by decide]
    omega
  exact fringe_rank h

lemma aug_whole (hv : v < 2^(2*p)) (hw : wt (2*p) v + 1 = p)
    (h : x ∈ augmented p v) : x < 2^(2+(2*p+3)) ∧ wt (2+(2*p+3)) x = p+1 := by
  obtain ⟨hi,he⟩ := aug_rank hv hw h
  have hh := (pack_lt hi).mpr (by decide : 0 < 2^2)
  have hg := wt_pack hi (by decide : 0 < 2^2)
  simp only [mul_zero,zero_add,show wt 2 0 = 0 by decide] at hh hg
  exact ⟨hh,by omega⟩

lemma floor_fixed (hv : v < 2^(2*p)) (hw : wt (2*p) v + 1 = p)
    (ht : T ⊆ belt p) (b : Bool) :
    sortBits (2*p+3) (floorSet p v ∪ mark v T b) = floorSet p v ∪ mark v T b := by
  apply sortBits_single_layer ((p : ℤ)+1)
  · rw [add_sub_cancel_right]
    intro x hx
    refine mem_union_left _ (mem_sdiff.mpr ⟨ball_le (by omega) hx, fun e => ?_⟩)
    have := (mem_filter.mp hx).2
    have := (aug_rank hv hw e).2
    omega
  · refine union_subset sdiff_subset ?_
    intro x hx
    obtain ⟨hr,he⟩ := aug_rank hv hw (surface_marks v ht hx)
    exact mem_filter.mpr ⟨mem_range.mpr hr,by omega⟩

theorem surface_profile (hv : v < 2^(2*p)) (hw : wt (2*p) v + 1 = p)
    (ht : T ⊆ belt p) (hf : filled p v B T b) :
    viewRows (2*p+3) (surface p v B T b) =
      (ball (2+(2*p+3)) ((p : ℤ)+1) \ augmented p v) ∪ mark v T b := by
  have hn := surface_nested (b := b) hv hw ht B
  have ha : sortBits (2*p+3) (strip p 0 B ∪ mark v T b) = ball (2*p+3) (p : ℤ) := by
    simpa using strip_sort (by decide : 0 ≤ 1) hv hw hf
  have hd : sortBits (2*p+3) (strip p 1 B ∪ mark v T b) =
      ball (2*p+3) ((p : ℤ)-1) := by
    simpa using strip_sort (by decide : 1 ≤ 1) hv hw hf
  have hs : augmented p v ⊆ range (2^(2*p+3)) := fun _ h =>
    mem_range.mpr (aug_rank hv hw h).1
  have small : mark v T b ⊆ range (2^(2*p+3)) := (surface_marks v ht).trans hs
  have upper : (ball (2+(2*p+3)) ((p : ℤ)+1) \ augmented p v) ∪ mark v T b ⊆
      range (2^(2+(2*p+3))) :=
    union_subset (sdiff_subset.trans (filter_subset _ _)) (fun _ h =>
      mem_range.mpr (aug_whole hv hw (surface_marks v ht h)).1)
  rw [viewRows, surface]
  apply pack_ext_bounded (sortBits_range _ _) upper
  intro i hi y hy
  rw [sortBits_pack hi, mem_union, mem_sdiff, high_ball hi hy, low_mem hs, low_mem small]
  change y < 4 at hy
  interval_cases y
  · rw [hn.col_zero, floor_fixed hv hw ht]
    simp [floorSet, show wt 2 0 = 0 by decide]
  · rw [hn.col_one, ha]
    simp [show wt 2 1 = 1 by decide]
  · rw [hn.col_two, ha]
    simp [show wt 2 2 = 1 by decide]
  · rw [hn.col_three, hd]
    norm_num [show wt 2 3 = 2 by decide, show (p : ℤ)+1-2 = (p : ℤ)-1 by omega]

lemma mark_dis {S₀ S₁ : Words} (sep : Disjoint S₀ S₁) (v : ℕ) :
    Disjoint (mark v S₀ true) (mark v S₁ false) := by
  rw [disjoint_left]
  intro x
  rw [← Nat.div_add_mod x (2^3), on_mark (Nat.mod_lt _ (by decide)),
    on_mark (Nat.mod_lt _ (by decide))]
  simp only [Bool.false_eq_true, false_and, and_false, false_or, true_and]
  rintro (⟨h,_⟩|⟨_,h⟩) ⟨k,h'⟩
  · omega
  · exact disjoint_left.mp sep h h'

theorem shifted_panels {S₀ S₁ : Words} (h : Shift p v B S₀ S₁) :
    ∃ U V : Rows, RowBound (2*p+3) U ∧ RowBound (2*p+3) V ∧
      (∀ x < 2^(2*p+3), tag4 (U x) = tag4 (V x)) ∧
      viewRows (2*p+3) U ∪ viewRows (2*p+3) V = ball (2+(2*p+3)) ((p : ℤ)+1) ∧
      viewRows (2*p+3) U ∩ viewRows (2*p+3) V =
        ball (2+(2*p+3)) ((p : ℤ)+1) \ augmented p v := by
  obtain ⟨hv,hw⟩ := h.holes v h.special
  have t₀ : S₀ ⊆ belt p := h.union ▸ subset_union_left
  have t₁ : S₁ ⊆ belt p := h.union ▸ subset_union_right
  refine ⟨surface p v B S₀ true, surface p v B S₁ false,
    board_bound _ _ _ _ _, board_bound _ _ _ _ _, fun x _ =>
      (surface_tag hv hw t₀ B x).trans (surface_tag hv hw t₁ B x).symm, ?_⟩
  rw [surface_profile (B := B) (b := true) hv hw t₀ h.fill₀,
    surface_profile (B := B) (b := false) hv hw t₁ h.fill₁]
  have split : mark v S₀ true ∪ mark v S₁ false = augmented p v := by
    simp only [mark,ite_true,Bool.false_eq_true,ite_false,augmented,insert_union,marked,
      ← image_union,h.union,fringe]
  constructor
  · ext x
    have hu : x ∈ augmented p v ↔ x ∈ mark v S₀ true ∨ x ∈ mark v S₁ false := by
      rw [← split, mem_union]
    have hb : x ∈ augmented p v → x ∈ ball (2+(2*p+3)) ((p : ℤ)+1) := by
      intro hx
      obtain ⟨hr,he⟩ := aug_whole hv hw hx
      exact mem_filter.mpr ⟨mem_range.mpr hr,by omega⟩
    simp only [mem_union,mem_sdiff]
    tauto
  · ext x
    have hd : x ∈ mark v S₀ true → x ∉ mark v S₁ false :=
      fun hx => disjoint_left.mp (mark_dis h.dis v) hx
    simp only [mem_inter,mem_union]
    tauto

end HT01.Sharp

namespace HT01.Sharp

open Finset

/-- Each hex digit records one four-point row, starting at label zero.
Bit i of that digit selects the high word i. -/
private def fourRows (r : ℕ) : Words :=
  (range 4).filter fun i =>
    (0x1053011000000355035300f000110530 : ℕ).testBit (4*(31-r)+i)

private theorem four_match : MatchAt 5 (negAt 32) fourRows := by
  have h : ∀ r ∈ range 32, tag4 (fourRows (negAt 32 r)) = tag4 (fourRows r) := by
    decide +kernel
  exact fun r hr => h r (mem_range.mpr hr)

private theorem four_profile : viewRows 5 fourRows = ball 7 2 := by
  apply sortBits_pack_ball (t := 2) (l := 5)
  intro y hy
  change y < 4 at hy
  interval_cases y <;> decide +kernel

/-- After the switch, low mask 5 supports the first high singleton. -/
private theorem four_gain : Gain 7 3 (pack 5 (shape (negAt 32) fourRows)) := by
  refine ⟨2^5*1+5, ?_, by decide⟩
  rw [sortBits_pack (t := 2) (l := 5) (by decide : 5 < 2^5)]
  decide +kernel

theorem trial_four : Trial 4 :=
  trial_of_glued_rows (k := 2) (l := 3) (R := fourRows) (by decide) (by decide)
    ⟨fun _ _ => filter_subset _ _, four_match, four_profile, four_gain⟩ actual_sort row_switch

end HT01.Sharp

namespace HT01.Sharp

open Finset Packed

/- At rank three take all words with final digit zero as holes, including 7.
The first colour consists of the rank-four words in the strip with even
maximum height over their first seven digits. Table addresses are in reading
order, so the final digit is the low bit of the address. -/
private def holes8 := holeMask 8 3
  0x5555555555555555555555555555555555555555555555555555555555555555

private def even8 : ℕ :=
  0x161668001610001000000000161000102828801028288028808000

private def odd8 := diff (topMask 8 3) even8

theorem shift_four : ∃ v B S₀ S₁, Shift 4 v B S₀ S₁ := by
  refine ⟨7, read 8 holes8, read 8 even8, read 8 odd8, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [holes8, holeMask, read_and, mem_inter, Packed.mem_slice] at hx
    exact ⟨hx.1.1, congrArg Nat.succ hx.1.2.1⟩
  · rw [mem_read]
    decide +kernel
  · rw [disjoint_iff_inter_eq_empty, ← read_and,
      show even8 &&& odd8 = 0 by decide +kernel, read_empty]
  · rw [← read_or, show even8 ||| odd8 = topMask 8 3 by decide +kernel, read_top]
    ext x
    simp only [cap, belt, mem_filter, mem_range, show 2 * 4 = (8 : ℕ) by decide]
    omega
  · change sortBits 8 ((ball 8 ↑(3 : ℕ) \ read 8 holes8) ∪ read 8 even8) =
      (ball 8 ↑(3 : ℕ)).erase 7
    have erase7 (X : Words) : X.erase 7 = X \ {7} := by
      ext x
      simp [and_comm]
    rw [erase7, ← read_single (by decide : 7 < 2^8), ← read_base, ← read_diff,
      ← read_or, ← read_compress, ← read_diff]
    exact congrArg (read 8) (by decide +kernel)
  · change sortBits 8 ((ball 8 ↑(3 : ℕ) \ read 8 holes8) ∪ read 8 odd8) = ball 8 ↑(3 : ℕ)
    rw [← read_base, ← read_diff, ← read_or, ← read_compress]
    exact congrArg (read 8) (by decide +kernel)

end HT01.Sharp

/-! Ordinary pairings below the threshold of the restricted induction. -/

namespace HT01.Sharp

open Finset Lift

private theorem short_solution {p : ℕ} (hp : 1 ≤ p) (hl : p < 4) :
    Sol (2*p) ((p : ℤ)-1) (Packed.cap (2*p) p) ∅ ∅ := by
  have he : p &&& p ≠ 0 := by rw [Nat.and_self]; omega
  have hb : pool 0 (2*p) p = Packed.cap (2*p) p := by
    rw [pool_complete (δ := 0) (by omega), ← pool_eq_packed,
        pool_complete (δ := 4) (by omega)]
  have q := P_central (a := p) hp
  simpa only [P, ite_eq_right he, Nat.sub_zero, Nat.cast_zero, sub_zero, ← two_mul, hb] using q

/- The two certificates encode the selected holes and red words. The first
   physical digit is the most significant digit in each Packed index. -/
private def holes5 : ℕ :=
  0x10001011400000001000101140001011401141400000000010001011400010114011414000001011401141440011014401440008000000001000101140001011401141440000101140114144001141440144000000001011401141440011414401440008001141440144040001048400000008000

private def red5 : ℕ :=
  0x160100102000000100001606680100066806684800000000020112066000160600100040800100162000002000044000004000800000000100001606680006100010004000010006681048400010484880488080000100066806404000164008802880000006684000688000006800800000000000

private theorem small5 : Packed.check 10 4 0 holes5 red5 = true := by
  decide +kernel

private def holes6 : ℕ :=
  (0x100010114000000010001011400010114011414400000000100010114000101140114144000010114011414400114144014400000000000010001011400010114011414400001011401141440011414401440000000010114011414400114144014404000011414401440000010000000000000000000000100010114000101140114144000010114011414400114144014400000000101140114044001141440144040000114144014400080100000800800800000010114011404400114144014402000011414401440400010000080080080000114142000206000104000000800000010400800080080004880800080000000 |||
    (0x10001011400000001000101140001011401141440000000000000000000000001000101140000000100010114000101140114144000000001000101140001011401140440000101140114144001141440144020000000000000000000000000010001011400000001000101140001011401141440000000010001011400010114011404400001011401141400011414401440200000000001000101140001011401140440000101140114144001141440144000000001010401141440011404401440400001141440144000001000200000000000 <<< 2048))

private def red6 : ℕ :=
  (0x10000160668000000160100100000161000100040000000001601001000010006680668288001000668066848801048288048808000000001000016066800161000100040000016102010484800104848804880000001000668104840001048400040000000060040004000000048008000000000000000010000160668001610001000400000040668104840001640488048800000010006681048280010484880488080001048488048808000480080000000000001000668104800001048488048800000104848804880800008008000000000001068400048800000480000000000000048800000000000008000000000000000 |||
    (0x1000016066800000016010010000016100010002000000000000000000000000016010010000000010000160668010006680668488000000016010010000100066806686880010006680668488010484880488000000000000000000000000000160100100000000100001606600100066806684880000001000016066800161000100020000016100010004000104840004000000000000100001606680016100010002080001610001000400010484000400080000100066810484000104820004000800010482000400080004080000080000000 <<< 2048))

private theorem small6 : Packed.check 12 5 0 holes6 red6 = true := by
  decide +kernel

theorem small_pairs {p : ℕ} (hp : 1 ≤ p) (hl : p < 7) (hne : p ≠ 4) :
    ∃ B S₀ S₁, Pairing p B S₀ S₁ := by
  have hs : Sol (2*p) ((p : ℤ)-1) (Packed.cap (2*p) p) ∅ ∅ := by
    by_cases h : p < 4
    · exact short_solution hp h
    obtain rfl | rfl : p = 5 ∨ p = 6 := by omega
    · exact Packed.check_even small5
    · exact Packed.check_even small6
  have hb : Packed.cap (2*p) p = belt p := by
    ext x
    simp only [Packed.cap, belt, mem_filter, mem_range]
    omega
  rw [hb] at hs
  obtain ⟨B, C, hd, hz⟩ := hs
  refine ⟨B, C false, C true, ?_, hd.separate, ?_, hz false false, hz true false⟩
  · intro x hx
    have hu := hd.holes hx
    simp only [level, mem_filter, mem_range] at hu
    omega
  · simpa only [sdiff_empty] using hd.cover

end HT01.Sharp

namespace HT01.Sharp

open Finset BinaryTiles Lift Lift.PowerAux

/-- An erased entry in the sorted panel is necessarily among the original
holes. The entire lower part survives because it is fixed by sorting. -/
private theorem vacancy_mem {n v : ℕ} {j : ℤ} {B S : Words}
    (hb : B ⊆ level n j) (hv : v ∈ level n j)
    (hs : sortBits n ((ball n j \ B) ∪ S) = (ball n j).erase v) : v ∈ B := by
  have lo : ball n (j-1) ⊆ ball n j \ B := by
    intro x hx
    obtain ⟨hr, hw⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hr, by omega⟩, fun h => ?_⟩
    have := (mem_filter.mp (hb h)).2
    omega
  obtain ⟨hr, hw⟩ := mem_filter.mp hv
  have hr' := mem_range.mp hr
  by_contra h
  have hm : v ∈ sortBits n (ball n j \ B) := by
    rw [sortBits_single_layer j lo sdiff_subset]
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hr, hw.le⟩, h⟩
  have hu : v ∈ sortBits n ((ball n j \ B) ∪ S) :=
    (sortBits_decode hr').mpr (profile_mono n subset_union_left ((sortBits_decode hr').mp hm))
  rw [hs] at hu
  exact (notMem_erase _ _) hu

/-- At a power of two the restricted pairing leaves one residual word.
Transfer it to the second colour, leaving a vacancy in the first. -/
theorem shift_large {p : ℕ} (hp : 7 ≤ p) (hk : ∃ k : ℕ, p+4 = 2^k) :
    ∃ v B S₀ S₁, Shift p v B S₀ S₁ := by
  obtain ⟨k, hk⟩ := hk
  have hb : pool 4 (p+p) p = belt p := by
    ext x
    simp only [pool, level, belt, two_mul, mem_filter, mem_range]
    omega
  have hs := (restricted_pairing seven).1 (p+4) p (.inr ⟨rfl, by omega, by omega⟩)
  unfold P at hs
  dsimp only at hs
  have hl : p < p+4 := by omega
  rw [ite_eq_left (power_and_low hk hl), word_power (by omega) hk hl,
    show p+4-4 = p by omega, show p+4+p-4 = p+p by omega,
    show ((p+4 : ℕ) : ℤ) - (4 : ℕ) = p by omega, hb] at hs
  have hy : onesWord p - 1 < 2^p := lt_of_le_of_lt (Nat.sub_le _ _) (onesWord_lt p)
  have hw := first_weight (h := p) (by omega)
  have hv := near hy hw p
  obtain ⟨B, C, hd, hz⟩ := transfer hs hv
    (fun _ hx ha hb => (open_neighbor hy hw hx ha hb).2) false
  have h₀ : sortBits (p+p) ((ball (p+p) ((p : ℤ)-1) \ B) ∪ C false) =
      (ball (p+p) ((p : ℤ)-1)).erase (2^p * (onesWord p-1)) := hz false false
  refine ⟨_, B, C false, C true, ?_, vacancy_mem hd.holes hv h₀, hd.separate, ?_, ?_, ?_⟩
  · intro x hx
    have hu := hd.holes hx
    simp only [level, mem_filter, mem_range] at hu
    rw [two_mul]
    omega
  · simpa only [sdiff_empty] using hd.cover
  · rw [two_mul]
    exact h₀
  · rw [two_mul]
    exact hz true false

end HT01.Sharp

/-! Energy and duality facts from the author's HomometricFactorizationSpectrum,
specialized to the existing HT01 profile and correlation definitions. -/
namespace HT01.Sharp

open Finset BinaryTiles DyadicLift
open scoped Classical

/-- Ordered pairs in the same residue class modulo `q`. -/
def energy (q : ℕ) (X : Finset ℕ) : ℕ :=
  ((X ×ˢ X).filter fun z => z.1 % q = z.2 % q).card

private theorem count_filter {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by
  simp

/-- For a fixed first point, the shift is a unique coordinate for the second point. -/
private theorem count_shifts {m q x : ℕ} {X : Finset ℕ}
    (hm : 0 < m) (h : q ∣ m) (a : X ⊆ range m) (hx : x < m) :
    (((range m).filter fun i => i % q = 0).filter fun i => (x + i) % m ∈ X).card =
      (X.filter fun y => x % q = y % q).card := by
  have same (i : ℕ) : i % q = 0 ↔ x % q = ((x + i) % m) % q := by
    rw [Nat.mod_mod_of_dvd _ h]
    constructor
    · intro hi
      rw [Nat.add_mod, hi, add_zero, Nat.mod_mod]
    · intro he
      have ht : x + 0 ≡ x + i [MOD q] := by
        rw [add_zero]
        exact he
      simpa [Nat.ModEq] using (Nat.ModEq.add_left_cancel' x ht).symm
  refine card_bij (fun i _ => (x + i) % m) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hir, hiX⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hiX, (same i).mp (mem_filter.mp hir).2⟩
  · intro i hi j hj he
    have ht : x + i ≡ x + j [MOD m] := he
    exact (Nat.ModEq.add_left_cancel' x ht).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1)
      (mem_range.mp (mem_filter.mp (mem_filter.mp hj).1).1)
  · intro y hy
    obtain ⟨hyX, hyq⟩ := mem_filter.mp hy
    let i := (y + m - x) % m
    have e : (x + i) % m = y := by
      dsimp [i]
      rw [Nat.add_mod_mod, Nat.add_sub_of_le (show x ≤ y + m by omega),
        Nat.add_mod_right, Nat.mod_eq_of_lt (mem_range.mp (a hyX))]
    refine ⟨i, mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (Nat.mod_lt _ hm), (same i).mpr ?_⟩, ?_⟩, e⟩
    · rw [e]
      exact hyq
    · rw [e]
      exact hyX

/-- For a divisor of the period, equal residues correspond to shifts divisible by it. -/
theorem energy_eq_sum_corr {m q : ℕ} {X : Finset ℕ}
    (hm : 0 < m) (h : q ∣ m) (a : X ⊆ range m) :
    energy q X = ∑ i ∈ (range m).filter (fun i => i % q = 0), corr m X i := by
  simp only [energy, corr, count_filter, sum_product]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  simp only [sum_boole, Nat.cast_id]
  exact (count_shifts hm h a (mem_range.mp (a hx))).symm

theorem energy_eq {m q : ℕ} {X Y : Finset ℕ} (hm : 0 < m) (h : q ∣ m)
    (a : X ⊆ range m) (b : Y ⊆ range m)
    (hc : ∀ i ∈ range m, corr m X i = corr m Y i) :
    energy q X = energy q Y := by
  rw [energy_eq_sum_corr hm h a, energy_eq_sum_corr hm h b]
  exact sum_congr rfl fun i hi => hc i (mem_filter.mp hi).1

private theorem mod_two_mul_iff (x y q : ℕ) :
    x % (2 * q) = y % (2 * q) ↔ x % 2 = y % 2 ∧ x / 2 % q = y / 2 % q := by
  rw [Nat.mod_mul, Nat.mod_mul (x := y)]
  omega

private theorem count_parity (q b : ℕ) (X : Finset ℕ) :
    (((X ×ˢ X).filter fun z => z.1 % (2 * q) = z.2 % (2 * q)).filter
      fun z => z.1 % 2 = b).card = energy q (sectionAt X b) := by
  unfold energy sectionAt
  refine card_bij (fun z _ => (z.1 / 2, z.2 / 2)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ h
    simp only [mem_filter, mem_product, mod_two_mul_iff] at h
    obtain ⟨⟨⟨hx, hy⟩, hxy, hq⟩, hb⟩ := h
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_image_of_mem _ (mem_filter.mpr ⟨hx, hb⟩),
       mem_image_of_mem _ (mem_filter.mpr ⟨hy, hxy.symm.trans hb⟩)⟩, hq⟩
  · rintro ⟨x, y⟩ h ⟨u, v⟩ k e
    simp only [mem_filter, mem_product, mod_two_mul_iff] at h k
    simp only [Prod.mk.injEq] at e ⊢
    omega
  · rintro ⟨u, v⟩ h
    simp only [mem_filter, mem_product, mem_image] at h
    obtain ⟨⟨⟨x, ⟨hx, hxb⟩, rfl⟩, ⟨y, ⟨hy, hyb⟩, rfl⟩⟩, hq⟩ := h
    refine ⟨(x, y), ?_, rfl⟩
    simp only [mem_filter, mem_product, mod_two_mul_iff]
    exact ⟨⟨⟨hx, hy⟩, hxb.trans hyb.symm, hq⟩, hxb⟩

/-- Each pair of equal residues has a common parity. Halving both entries then
identifies its class modulo `2 * q` with a class modulo `q` in that section. -/
theorem energy_split (q : ℕ) (X : Finset ℕ) :
    energy (2 * q) X = energy q (sectionAt X 0) + energy q (sectionAt X 1) := by
  let P := (X ×ˢ X).filter fun z => z.1 % (2 * q) = z.2 % (2 * q)
  have odd : (P.filter fun z => ¬ z.1 % 2 = 0) = P.filter fun z => z.1 % 2 = 1 := by
    apply filter_congr
    intro z _
    omega
  change P.card = _
  rw [← card_filter_add_card_filter_not (s := P) (fun z => z.1 % 2 = 0), odd]
  exact congrArg₂ (· + ·) (count_parity q 0 X) (count_parity q 1 X)

/-- The points landing in `X` after a cyclic translation are as numerous as `X`. -/
private theorem shift_preimage_card {m i : ℕ} {X : Finset ℕ}
    (hm : 0 < m) (a : X ⊆ range m) (hi : i ∈ range m) :
    ((range m).filter fun x => (x + i) % m ∈ X).card = X.card := by
  refine card_bij (fun x _ => (x + i) % m) (fun _ hx => (mem_filter.mp hx).2) ?_ ?_
  · intro x hx y hy he
    have ht : x + i ≡ y + i [MOD m] := he
    exact (Nat.ModEq.add_right_cancel' i ht).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp hx).1) (mem_range.mp (mem_filter.mp hy).1)
  · intro y hy
    have hil : i ≤ y + m := (mem_range.mp hi).le.trans (Nat.le_add_left _ _)
    let x := (y + m - i) % m
    have e : (x + i) % m = y := by
      dsimp [x]
      rw [Nat.mod_add_mod, Nat.sub_add_cancel hil, Nat.add_mod_right,
        Nat.mod_eq_of_lt (mem_range.mp (a hy))]
    exact ⟨x, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm), e.symm ▸ hy⟩, e⟩

/-- Inclusion-exclusion for a set and its translated preimage, with no subtraction. -/
theorem complement_corr_add {m i : ℕ} {X : Finset ℕ}
    (hm : 0 < m) (a : X ⊆ range m) (hi : i ∈ range m) :
    corr m (range m \ X) i + X.card + X.card = m + corr m X i := by
  let T := (range m).filter fun x => (x + i) % m ∈ X
  have ht : T.card = X.card := shift_preimage_card hm a hi
  have hu : X ∪ T ⊆ range m := union_subset a (filter_subset _ _)
  have inside : corr m X i = (X ∩ T).card := by
    unfold corr
    congr 1
    ext x
    simp only [T, mem_filter, mem_inter]
    exact ⟨fun ⟨hx, hxi⟩ => ⟨hx, a hx, hxi⟩, fun ⟨hx, _, hxi⟩ => ⟨hx, hxi⟩⟩
  have outside : corr m (range m \ X) i = (range m \ (X ∪ T)).card := by
    unfold corr
    congr 1
    ext x
    have hxi : (x + i) % m ∈ range m := mem_range.mpr (Nat.mod_lt _ hm)
    simp only [T, mem_filter, mem_sdiff, mem_union, hxi]
    tauto
  have hc := card_union_add_card_inter X T
  rw [ht] at hc
  rw [outside, inside, Nat.add_assoc, ← hc, ← Nat.add_assoc,
    card_sdiff_add_card_eq_card hu, card_range]

theorem complement_corr {m : ℕ} {X Y : Finset ℕ}
    (hm : 0 < m) (a : X ⊆ range m) (b : Y ⊆ range m) (v : X.card = Y.card)
    (hc : ∀ i ∈ range m, corr m X i = corr m Y i) :
    ∀ i ∈ range m, corr m (range m \ X) i = corr m (range m \ Y) i := by
  intro i hi
  have hx := complement_corr_add hm a hi
  have hy := complement_corr_add hm b hi
  rw [v, hc i hi] at hx
  exact Nat.add_right_cancel (Nat.add_right_cancel (hx.trans hy.symm))

section Duality

variable {n b : ℕ} {S X : Finset ℕ} {F G : BinaryTiles.Family}

theorem section_compl (hb : b < 2) :
    sectionAt (range (2^(n+1)) \ X) b = range (2^n) \ sectionAt X b := by
  ext x
  simp only [in_section hb, mem_sdiff, mem_range, pow_succ]
  exact and_congr (by omega) Iff.rfl

theorem fork_unmarked (hs : n ∉ S) :
    S ∈ fork n F G ↔ S ∈ F ∨ S ∈ G := by
  constructor
  · intro h
    rcases fork_mem h with h | h | ⟨T, _, _, rfl⟩
    · exact .inl h
    · exact .inr h
    · exact False.elim (hs (mem_insert_self ..))
  · exact fun h => h.elim (fork_left n) (fork_right n)

theorem fork_marked (f : BinaryTiles.Closed n F) (g : BinaryTiles.Closed n G)
    (hs : n ∉ S) : insert n S ∈ fork n F G ↔ S ∈ F ∧ S ∈ G := by
  constructor
  · intro h
    rcases fork_mem h with h | h | ⟨T, ht, hu, e⟩
    · exact False.elim (f.omit h (mem_insert_self ..))
    · exact False.elim (g.omit h (mem_insert_self ..))
    · have et : T = S := by
        simpa only [erase_insert (f.omit ht), erase_insert hs] using
          congrArg (fun u : Finset ℕ => u.erase n) e
      subst T
      exact ⟨ht, hu⟩
  · exact fun h => fork_both n h.1 h.2

theorem dual {n : ℕ} {X S : Finset ℕ} (a : X ⊆ range (2^n)) (b : S ⊆ range n) :
    S ∈ profile n X ↔ range n \ S ∉ profile n (range (2^n) \ X) := by
  induction n generalizing X S with
  | zero =>
    have es : S = ∅ := by simpa using b
    have hx : X ⊆ {0} := by simpa using a
    by_cases h : 0 ∈ X
    · have ex : X = {0} := Subset.antisymm hx (singleton_subset_iff.mpr h)
      simp [ex, es, profile]
    · have ex : X = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x h'
        have he : x = 0 := mem_singleton.mp (hx h')
        exact h (he ▸ h')
      simp [ex, es, profile]
  | succ n ih =>
    let T := S.erase n
    have t : T ⊆ range n := by
      intro i hi
      obtain ⟨hne, hs⟩ := mem_erase.mp hi
      have := mem_range.mp (b hs)
      exact mem_range.mpr (by omega)
    have hn : n ∉ T := notMem_erase _ _
    have hu : n ∉ range n \ T := by simp
    have hz := ih (section_range a (by decide : 0 < 2)) t
    have ho := ih (section_range a (by decide : 1 < 2)) t
    rw [profile, profile, section_compl (by decide : 0 < 2), section_compl (by decide : 1 < 2)]
    by_cases h : n ∈ S
    · have es : insert n T = S := insert_erase h
      have ec : range (n+1) \ insert n T = range n \ T := by
        ext i
        by_cases hi : i ∈ T
        · simp [hi]
        · simp [hi]
          omega
      rw [← es, ec, fork_marked (profile_closed ..) (profile_closed ..) hn,
        fork_unmarked hu, hz, ho, not_or]
    · have es : S = T := (erase_eq_of_notMem h).symm
      have ec : range (n+1) \ T = insert n (range n \ T) := by
        ext i
        by_cases hi : i = n
        · subst i
          simp [hn]
        · simp only [mem_insert, mem_sdiff, mem_range, hi, false_or]
          exact and_congr (by omega) Iff.rfl
      rw [es, ec, fork_unmarked hn, fork_marked (profile_closed ..) (profile_closed ..) hu,
        hz, ho]
      tauto

end Duality

theorem energy_first (X : Finset ℕ) : energy 1 X = X.card^2 := by
  rw [energy, filter_true_of_mem (by intros; omega), card_product, sq]

variable {n i : ℕ} {X Y : Finset ℕ}

theorem empty_present {n : ℕ} (a : X ⊆ range (2^n)) :
    ∅ ∈ profile n X ↔ 0 < X.card := by
  rw [← profile_card a, card_pos]
  exact ⟨fun h => ⟨_,h⟩,fun ⟨_,h⟩ => (profile_closed n X).down h (empty_subset _)⟩

theorem low_active {n : ℕ} {F G : Family} (f : Closed n F) (g : Closed n G) :
    {n} ∈ fork n F G ↔ ∅ ∈ F ∧ ∅ ∈ G :=
  fork_marked f g (notMem_empty n)

theorem higher_active {n : ℕ} {F G : Family} (a : i < n) :
    {i} ∈ fork n F G ↔ {i} ∈ F ∨ {i} ∈ G :=
  fork_unmarked (by simp [a.ne'])

/-- The drop in the number of colliding ordered pairs detects each individual
branching level. Bit positions are numbered from the top. -/
theorem digit_energy {i j : ℕ} (w : i+j+1=n) (a : X ⊆ range (2^n)) :
    energy (2^(j+1)) X ≤ energy (2^j) X ∧
    ({i} ∈ profile n X ↔ energy (2^(j+1)) X < energy (2^j) X) := by
  induction j generalizing n X with
  | zero =>
    simp only [Nat.add_zero] at w
    subst n
    rw [profile,low_active (profile_closed ..) (profile_closed ..),
      empty_present (section_range a (by decide : 0<2)),
      empty_present (section_range a (by decide : 1<2)),pow_succ',pow_zero,
      energy_split,energy_first,energy_first,energy_first,← sections_card X]
    generalize (sectionAt X 0).card = l
    generalize (sectionAt X 1).card = r
    rw [add_sq]
    have hp : 0 < 2*l*r ↔ 0 < l ∧ 0 < r := by simp
    omega
  | succ j ih =>
    subst n
    obtain ⟨hu,u⟩ := ih rfl (section_range a (by decide : 0<2))
    obtain ⟨hv,v⟩ := ih rfl (section_range a (by decide : 1<2))
    rw [← add_assoc i j 1,profile,higher_active (by omega),u,v,pow_succ' 2 (j+1),energy_split]
    rw [pow_succ' 2 j, energy_split (2^j) X]
    rw [pow_succ' 2 j] at hu hv
    omega

theorem tiny_mask {S : Finset ℕ} (a : X ⊆ range (2^n)) (b : Y ⊆ range (2^n))
    (hc : ∀ t ∈ range (2^n), corr (2^n) X t = corr (2^n) Y t) (h : S.card ≤ 1)
    (s : S ∈ profile n X) : S ∈ profile n Y := by
  rcases Nat.eq_zero_or_pos S.card with z|p
  · rw [card_eq_zero.mp z,empty_present b,← BinarySeparation.same_size a b hc,← empty_present a]
    rwa [← card_eq_zero.mp z]
  obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card=1 by omega)
  have hi := mem_range.mp ((profile_closed n X).bound s (mem_singleton_self i))
  let j := n-1-i
  have g : i+j+1=n := by dsimp [j]; omega
  have en (r : ℕ) (v : r ≤ n) : energy (2^r) X = energy (2^r) Y :=
    energy_eq (by positivity) (pow_dvd_pow 2 v) a b hc
  rw [(digit_energy g b).2,← en (j+1) (by omega),← en j (by omega)]
  exact (digit_energy g a).2.mp s

end HT01.Sharp

/-! A two-position energy test in the presence of a mask missing just one
digit. Indices in masks run from the top, so the first position is n-1. -/
namespace HT01.Sharp

open Finset BinaryTiles DyadicLift
open scoped Classical

variable {n i j q : ℕ} {X Y : Words}

private theorem energy_step (j : ℕ) (X : Words) :
    energy (2^(j+1)) X =
      energy (2^j) (sectionAt X 0) + energy (2^j) (sectionAt X 1) := by
  rw [pow_succ', energy_split]

private theorem full_section {b : ℕ} (hb : b < 2) (n : ℕ) :
    sectionAt (range (2^(n+1))) b = range (2^n) := by
  ext x
  rw [in_section hb, mem_range, mem_range, pow_succ]
  omega

private theorem full_energy (w : i+j=n) :
    energy (2^j) (range (2^n)) = 2^i * 2^n := by
  induction j generalizing n with
  | zero =>
    simp only [add_zero] at w
    subst n
    rw [pow_zero, energy_first, card_range, sq]
  | succ j ih =>
    subst n
    rw [← add_assoc i j 1, energy_step, full_section (by decide : 0 < 2),
      full_section (by decide : 1 < 2), ih rfl, pow_succ 2 (i+j)]
    ring

private theorem cube_subset {S : Words} (hs : S ∈ profile n X) :
    S.powerset ⊆ profile n X :=
  fun _ ht => (profile_closed ..).down hs (mem_powerset.mp ht)

private theorem full_drop (a : X ⊆ range (2^(i+j+1)))
    (h : range (i+j+1) ∈ profile (i+j+1) X) :
    energy (2^j) X = energy (2^(j+1)) X + 2^i * 2^(i+j+1) := by
  have hcard := card_le_card (cube_subset h)
  rw [card_powerset, card_range, profile_card a] at hcard
  rw [eq_of_subset_of_card_le a (by simpa using hcard),
    full_energy (i:=i+1) (j:=j) (by omega),
    full_energy (i:=i) (j:=j+1) (by omega), pow_succ 2 i]
  ring

/-- An additional position is present exactly when the size exceeds that
of the guaranteed subcube. -/
private theorem extra_position (hq : q < n) (a : X ⊆ range (2^n))
    (h : (range n).erase q ∈ profile n X) :
    2^n ≤ 2 * X.card ∧ ({q} ∈ profile n X ↔ 2^n < 2 * X.card) := by
  have hs := cube_subset h
  have he : 2^n = 2 * ((range n).erase q).powerset.card := by
    rw [card_powerset, card_erase_of_mem (mem_range.mpr hq), card_range,
      ← pow_succ', Nat.sub_add_cancel (by omega)]
  have hu := card_le_card hs
  rw [profile_card a] at hu
  refine ⟨by omega, ?_, ?_⟩
  · intro hm
    by_contra! hz
    have e := eq_of_subset_of_card_le hs (by rw [profile_card a]; omega)
    rw [← e] at hm
    exact notMem_erase q _ ((mem_powerset.mp hm) (mem_singleton_self q))
  · intro hz
    by_contra hm
    have hr : profile n X ⊆ ((range n).erase q).powerset := by
      intro S hS
      apply mem_powerset.mpr
      intro x hx
      refine mem_erase.mpr ⟨?_, (profile_closed ..).bound hS hx⟩
      rintro rfl
      exact hm ((profile_closed ..).down hS (singleton_subset_iff.mpr hx))
    have := card_le_card hr
    rw [profile_card a] at this
    omega

private theorem omit_children (hq : q < n)
    (h : (range (n+1)).erase q ∈ profile (n+1) X) :
    (range n).erase q ∈ profile n (sectionAt X 0) ∧
    (range n).erase q ∈ profile n (sectionAt X 1) := by
  have he : (range (n+1)).erase q = insert n ((range n).erase q) := by
    ext x
    simp only [mem_erase, mem_insert, mem_range]
    omega
  rwa [he, profile, fork_marked (profile_closed ..) (profile_closed ..) (by simp)] at h

/-- The two sides of the comparison are natural numbers, so no truncated
difference occurs. -/
def pairLeft (n q i j : ℕ) (X : Words) : ℕ :=
  4 * energy (2^(j+1)) X + if q < i then 4 * 2^i * X.card else 2 * 2^i * 2^n

def pairRight (n q i j : ℕ) (X : Words) : ℕ :=
  4 * energy (2^j) X + if q < i then 2^i * 2^n else 0

private theorem pairLeft_step (n q i j : ℕ) (X : Words) :
    pairLeft (n+1) q i (j+1) X =
    pairLeft n q i j (sectionAt X 0) + pairLeft n q i j (sectionAt X 1) := by
  unfold pairLeft
  rw [energy_step (j+1) X, ← sections_card X, pow_succ 2 n]
  split <;> ring

private theorem pairRight_step (n q i j : ℕ) (X : Words) :
    pairRight (n+1) q i (j+1) X =
    pairRight n q i j (sectionAt X 0) + pairRight n q i j (sectionAt X 1) := by
  unfold pairRight
  rw [energy_step j X, pow_succ 2 n]
  split <;> ring

private theorem branch_excess (a b r : ℕ) (ha : r ≤ 2*a) (hb : r ≤ 2*b) :
    4*(a^2+b^2) + 4*r*(a+b) ≤ 4*(a+b)^2 + r*(r*2) ∧
    (r < 2*a ∧ r < 2*b ↔ 4*(a^2+b^2) + 4*r*(a+b) < 4*(a+b)^2 + r*(r*2)) := by
  have he : 4*(a+b)^2 + r*(r*2) =
      4*(a^2+b^2) + 4*r*(a+b) + 2*((2*a-r)*(2*b-r)) := by
    zify [ha, hb]
    ring
  have hp : 0 < 2 * ((2*a-r)*(2*b-r)) ↔ r < 2*a ∧ r < 2*b := by
    simp only [pos_iff_ne_zero, mul_ne_zero_iff]
    omega
  omega

private theorem pair_first_mark (hq : q < i) (a : X ⊆ range (2^(i+1)))
    (h : (range (i+1)).erase q ∈ profile (i+1) X) :
    pairLeft (i+1) q i 0 X ≤ pairRight (i+1) q i 0 X ∧
    ({q,i} ∈ profile (i+1) X ↔ pairLeft (i+1) q i 0 X < pairRight (i+1) q i 0 X) := by
  obtain ⟨h₀,h₁⟩ := omit_children hq h
  obtain ⟨b₀,e₀⟩ := extra_position hq (section_range a (by decide : 0 < 2)) h₀
  obtain ⟨b₁,e₁⟩ := extra_position hq (section_range a (by decide : 1 < 2)) h₁
  rw [profile, show ({q,i} : Words) = insert i {q} from Finset.insert_comm q i ∅,
    fork_marked (profile_closed ..) (profile_closed ..) (by simp [hq.ne']), e₀, e₁]
  unfold pairLeft pairRight
  rw [ite_eq_left hq, ite_eq_left hq, energy_step 0 X, pow_zero,
    energy_first, energy_first, energy_first, ← sections_card X, pow_succ 2 i]
  exact branch_excess _ _ _ b₀ b₁

private theorem pair_first_omitted (a : X ⊆ range (2^(i+j+1+1)))
    (h : (range (i+j+1+1)).erase (i+j+1) ∈ profile (i+j+1+1) X) :
    pairLeft (i+j+1+1) (i+j+1) i (j+1) X ≤ pairRight (i+j+1+1) (i+j+1) i (j+1) X ∧
    ({i+j+1,i} ∈ profile (i+j+1+1) X ↔
      pairLeft (i+j+1+1) (i+j+1) i (j+1) X < pairRight (i+j+1+1) (i+j+1) i (j+1) X) := by
  have a₀ := section_range a (by decide : 0 < 2)
  have a₁ := section_range a (by decide : 1 < 2)
  obtain ⟨b₀,e₀⟩ := digit_energy (i:=i) (j:=j) rfl a₀
  obtain ⟨b₁,e₁⟩ := digit_energy (i:=i) (j:=j) rfl a₁
  have hi : i < i+j+1 := by omega
  rw [range_add_one, erase_insert (by simp), profile, fork_unmarked (by simp)] at h
  rw [profile, fork_marked (profile_closed ..) (profile_closed ..) (by simp [hi.ne']), e₀, e₁]
  have hpow : 2*2^i*2^(i+j+1+1) = 4*(2^i*2^(i+j+1)) := by
    rw [pow_succ 2 (i+j+1)]
    ring
  unfold pairLeft pairRight
  rw [ite_eq_right hi.not_gt, ite_eq_right hi.not_gt, energy_step (j+1) X,
    energy_step j X, hpow]
  have hp : 0 < 2^i * 2^(i+j+1) := by positivity
  rcases h with h₀|h₁
  · have := full_drop a₀ h₀
    omega
  · have := full_drop a₁ h₁
    omega

/-- The comparison detects a two-position mask when all masks avoiding q
are available. In the recursive case each child contributes a nonnegative
difference, and at least one must be positive. -/
theorem pair_energy (w : i+j+1 = n) (hq : q < n) (hne : q ≠ i)
    (a : X ⊆ range (2^n)) (h : (range n).erase q ∈ profile n X) :
    pairLeft n q i j X ≤ pairRight n q i j X ∧
    ({q,i} ∈ profile n X ↔ pairLeft n q i j X < pairRight n q i j X) := by
  induction j generalizing n X with
  | zero =>
    simp only [Nat.add_zero] at w
    subst n
    exact pair_first_mark (by omega) a h
  | succ j ih =>
    have hn : n = i+j+1+1 := by omega
    clear w
    subst n
    by_cases he : q = i+j+1
    · subst q
      exact pair_first_omitted a h
    have hq' : q < i+j+1 := by omega
    obtain ⟨h₀,h₁⟩ := omit_children hq' h
    obtain ⟨b₀,e₀⟩ := ih rfl hq' (section_range a (by decide : 0 < 2)) h₀
    obtain ⟨b₁,e₁⟩ := ih rfl hq' (section_range a (by decide : 1 < 2)) h₁
    have hs : i+j+1 ∉ ({q,i} : Words) := by
      simp only [mem_insert, mem_singleton]
      omega
    rw [pairLeft_step, pairRight_step, profile, fork_unmarked hs, e₀, e₁]
    omega

theorem pair_transfer (a : X ⊆ range (2^n)) (b : Y ⊆ range (2^n))
    (hc : ∀ t ∈ range (2^n), corr (2^n) X t = corr (2^n) Y t)
    (hq : q < n) (hx : (range n).erase q ∈ profile n X)
    (hy : (range n).erase q ∈ profile n Y)
    (s : {q,i} ∈ profile n X) : {q,i} ∈ profile n Y := by
  by_cases he : q = i
  · subst i
    exact tiny_mask a b hc (by simp) s
  have hi := mem_range.mp ((profile_closed ..).bound s (show i ∈ ({q,i} : Words) by simp))
  let j := n-1-i
  have w : i+j+1=n := by dsimp [j]; omega
  have en (r : ℕ) (v : r ≤ n) : energy (2^r) X = energy (2^r) Y :=
    energy_eq (by positivity) (pow_dvd_pow 2 v) a b hc
  apply (pair_energy w hq he b hy).2.mpr
  simpa only [pairLeft, pairRight, en (j+1) (by omega), en j (by omega),
    BinarySeparation.same_size a b hc] using (pair_energy w hq he a hx).2.mp s

end HT01.Sharp

/-! Equality at the obstruction bound determines a mask missing one position.
Up to three digits per factor, the two-position test then transfers the
entire profile. No residue-class information is required. -/
namespace HT01.Sharp

open Finset BinaryTiles DyadicLift
open scoped Classical

variable {d n q : ℕ} {F : Family} {X Y : Words}

/-- Each summand in the size bound for a host without a balanced split. -/
private theorem layer_le_barrier (f : BinaryTiles.Closed (d+d) F)
    (h : ¬ Masks d d F F) (j : ℕ) :
    (layer F j).card ≤ (layer (barrier d) j).card := by
  rw [barrier_layer]
  split
  · exact layer_bound f j
  · rename_i hj
    by_cases hlt : j < d+d
    · exact large_bound f h (by omega) hlt
    have he : layer F j = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro S hs
      obtain ⟨hm, hc⟩ := mem_filter.mp hs
      have e : S = range (d+d) :=
        eq_of_subset_of_card_le (f.bound hm) (by rw [card_range]; omega)
      exact h (masks_of_cover f f hm hm (by omega) (by omega) (by
        rw [e]
        exact subset_union_left))
    rw [he, card_empty]
    exact Nat.zero_le _

/-- Every extremal profile saturates the layer bounds simultaneously. -/
theorem barrier_layer_eq (f : BinaryTiles.Closed (d+d) F)
    (h : ¬ Masks d d F F) (hs : (barrier d).card ≤ F.card)
    (j : ℕ) (hj : j ≤ d+d) :
    (layer F j).card = (layer (barrier d) j).card := by
  refine le_antisymm (layer_le_barrier f h j) ?_
  by_contra! ht
  rw [total_layers (barrier_closed d), total_layers f] at hs
  exact (not_lt_of_ge hs) (sum_lt_sum (fun k _ => layer_le_barrier f h k)
    ⟨j, mem_range.mpr (Nat.lt_succ_of_le hj), ht⟩)

/-- In any positive dimension, equality forces the barrier profile up to a
choice of the omitted position. -/
theorem barrier_rigid (hd : 0 < d) (f : BinaryTiles.Closed (d+d) F)
    (h : ¬ Masks d d F F) (hs : (barrier d).card ≤ F.card) :
    ∃ q < d+d, ∀ S ⊆ range (d+d), S ∈ F ↔ S.card < d ∨ q ∉ S := by
  have ht := barrier_layer_eq f h hs (d+d-1) (by omega)
  rw [barrier_layer, ite_eq_right (by omega), Nat.choose_self] at ht
  obtain ⟨I, hm⟩ := card_pos.mp (show 0 < (layer F (d+d-1)).card by omega)
  obtain ⟨hI, hc⟩ := mem_filter.mp hm
  have he : (range (d+d) \ I).card = 1 := by
    rw [card_sdiff_of_subset (f.bound hI), card_range]
    omega
  obtain ⟨q, hq⟩ := card_eq_one.mp he
  have hp : q ∈ range (d+d) \ I := by rw [hq]; simp
  obtain ⟨hq', hn⟩ := mem_sdiff.mp hp
  have e : I = (range (d+d)).erase q := by
    apply eq_of_subset_of_card_le
    · intro x hx
      exact mem_erase.mpr ⟨fun eq => hn (eq ▸ hx), f.bound hI hx⟩
    · rw [card_erase_of_mem hq', card_range, hc]
  refine ⟨q, mem_range.mp hq', ?_⟩
  intro S hS
  constructor
  · intro hm
    by_cases hm' : q ∈ S
    · left
      by_contra! hh
      apply h (masks_of_cover f f hI hm (by omega) hh ?_)
      intro x hx
      by_cases hxq : x = q
      · exact mem_union_right _ (hxq.symm ▸ hm')
      · exact mem_union_left _ (e.symm ▸ mem_erase.mpr ⟨hxq,hx⟩)
    · exact .inr hm'
  · rintro (hl|hnq)
    · have hc' := barrier_layer_eq f h hs S.card (by omega)
      rw [barrier_layer, ite_eq_left hl] at hc'
      have eql : layer F S.card = powersetCard S.card (range (d+d)) := by
        apply eq_of_subset_of_card_le
        · intro T hT
          obtain ⟨hm, heq⟩ := mem_filter.mp hT
          exact mem_powersetCard.mpr ⟨f.bound hm, heq⟩
        · rw [card_powersetCard, card_range, hc']
      have hl' : S ∈ layer F S.card := by
        rw [eql]
        exact mem_powersetCard.mpr ⟨hS,rfl⟩
      exact (mem_filter.mp hl').1
    · apply f.down hI
      rw [e]
      intro x hx
      exact mem_erase.mpr ⟨fun eq => hnq (eq ▸ hx), hS hx⟩

/-- A complementary singleton detects a mask with one omitted position. -/
theorem omitted_transfer (a : X ⊆ range (2^n)) (b : Y ⊆ range (2^n))
    (hc : ∀ t ∈ range (2^n), corr (2^n) X t = corr (2^n) Y t)
    (hq : q < n) (h : (range n).erase q ∈ profile n X) :
    (range n).erase q ∈ profile n Y := by
  have sub : (range n).erase q ⊆ range n := erase_subset _ _
  have hc' := complement_corr (by positivity) b a
    (BinarySeparation.same_size a b hc).symm (fun t ht => (hc t ht).symm)
  have hi : (range n \ (range n).erase q).card ≤ 1 := by
    rw [card_sdiff_of_subset sub, card_erase_of_mem (mem_range.mpr hq), card_range]
    omega
  rw [dual b sub]
  intro hs
  exact (dual a sub).mp h (tiny_mask sdiff_subset sdiff_subset hc' hi hs)

/-- Below the first separating exponent, a host at the obstruction bound
without a balanced split determines its homometric mate's entire profile. -/
theorem profile_eq_small (hd : 0 < d) (hu : d ≤ 3)
    (a : X ⊆ range (2^(d+d))) (b : Y ⊆ range (2^(d+d)))
    (hc : ∀ t ∈ range (2^(d+d)), corr (2^(d+d)) X t = corr (2^(d+d)) Y t)
    (hs : (barrier d).card ≤ Y.card) (hy : ¬ Fits d d Y Y) :
    profile (d+d) X = profile (d+d) Y := by
  have bad : ¬ Masks d d (profile (d+d) Y) (profile (d+d) Y) :=
    mt (fits_iff b b).mpr hy
  rw [← profile_card b] at hs
  obtain ⟨q,hq,hr⟩ := barrier_rigid hd (profile_closed ..) bad hs
  have hY : (range (d+d)).erase q ∈ profile (d+d) Y :=
    (hr _ (erase_subset _ _)).mpr (.inr (notMem_erase q _))
  have hc' : ∀ t ∈ range (2^(d+d)), corr (2^(d+d)) Y t = corr (2^(d+d)) X t :=
    fun t ht => (hc t ht).symm
  have hX := omitted_transfer b a hc' hq hY
  symm
  apply eq_of_subset_of_card_le
  · intro S hS
    have sub := (profile_closed ..).bound hS
    by_cases hm : q ∈ S
    · have hl := ((hr S sub).mp hS).resolve_right (not_not.mpr hm)
      by_cases ht : S.card ≤ 1
      · exact tiny_mask b a hc' ht hS
      have he : (S.erase q).card = 1 := by rw [card_erase_of_mem hm]; omega
      obtain ⟨i,hi⟩ := card_eq_one.mp he
      have e : S = {q,i} := by rw [← hi, insert_erase hm]
      rw [e] at hS ⊢
      exact pair_transfer b a hc' hq hY hX hS
    · apply (profile_closed ..).down hX
      intro x hx
      exact mem_erase.mpr ⟨fun eq => hm (eq ▸ hx), sub hx⟩
  · rw [profile_card a, profile_card b, BinarySeparation.same_size a b hc]

/-- The obstruction uses correlations alone, independently of any equal
counts in smaller residue classes. -/
theorem fits_of_corr_small (hd : 0 < d) (hu : d ≤ 3)
    (a : X ⊆ range (2^(d+d))) (b : Y ⊆ range (2^(d+d)))
    (hc : ∀ t ∈ range (2^(d+d)), corr (2^(d+d)) X t = corr (2^(d+d)) Y t)
    (hs : 3*4^d/4 - ((2*d).choose d)/2 ≤ Y.card) (hx : Fits d d X X) :
    Fits d d Y Y := by
  by_contra hy
  have h := profile_eq_small hd hu a b hc (by rwa [barrier_size hd]) hy
  have hm := hx.masks
  rw [h] at hm
  exact hy ((fits_iff b b).mpr hm)

theorem no_trial_small {d : ℕ} (hd : 2 ≤ d) (hu : d ≤ 3) : ¬ Trial d := by
  rintro ⟨X,Y,⟨a,b,hc,_⟩,_,hs,hx,hy⟩
  exact hy (fits_of_corr_small (by omega) hu a b hc hs.ge hx)

end HT01.Sharp

/-! Equality of counts modulo the half period determines the entire profile.
Each remaining row has one bit, so its sorted form is fixed by its size. -/
namespace HT01.Sharp

open Finset BinaryTiles DyadicLift
open scoped Classical

theorem profile_residue {n : ℕ} {X Y : Words}
    (a : X ⊆ range (2^(1+n))) (b : Y ⊆ range (2^(1+n)))
    (hc : ∀ r ∈ range (2^n), cnt (2^n) X r = cnt (2^n) Y r) :
    profile (1+n) X = profile (1+n) Y := by
  let R (Z : Words) : Rows := fun r => (range (2^1)).filter fun y => 2^n*y+r ∈ Z
  have repack {Z : Words} (hz : Z ⊆ range (2^(1+n))) : pack n (R Z) = Z := by
    apply pack_ext_bounded (pack_range (fun _ _ => filter_subset _ _)) hz
    intro r hr y hy
    rw [pack_mem hr]
    simp only [mem_filter, mem_range, hy, true_and]
  have one : ∀ L ∈ (range (2^1)).powerset, sortBits 1 L = range L.card := by
    decide +kernel
  rw [← repack a, ← repack b]
  apply profile_of_sortBits_eq
  apply sortBits_pack_congr
  intro r hr
  rw [one (R X r) (mem_powerset.mpr (filter_subset _ _)),
    one (R Y r) (mem_powerset.mpr (filter_subset _ _)),
    ← pack_cnt (R:=R X) hr, ← pack_cnt (R:=R Y) hr, repack a, repack b,
    hc r (mem_range.mpr hr)]

/-- No split can distinguish two hosts at a finer precision than the
quarter period. This bound requires only the histogram equality. -/
theorem precision_of_counts {d e r : ℕ} {X Y : Words} (hd : 0 < d+e)
    (a : X ⊆ range (2^(d+e))) (b : Y ⊆ range (2^(d+e)))
    (hr : ∀ i ∈ range (2^r), cnt (2^r) X i = cnt (2^r) Y i)
    (hx : Fits d e X X) (hy : ¬ Fits d e Y Y) : r+2 ≤ d+e := by
  by_contra! h
  let n := d+e-1
  have hn : d+e = 1+n := by dsimp [n]; omega
  have ch := coarsen_cnt (q:=2^n) (by positivity)
    (pow_dvd_pow 2 (show n ≤ r by omega)) hr
  have he : profile (d+e) X = profile (d+e) Y := by
    rw [hn] at a b ⊢
    exact profile_residue a b ch
  have hm := hx.masks
  rw [he] at hm
  exact hy ((fits_iff b b).mpr hm)

theorem precision {d r : ℕ} {X Y : Words} (hd : 0 < d)
    (a : X ⊆ range (2^(d+d))) (b : Y ⊆ range (2^(d+d)))
    (hc : ∀ t ∈ range (2^(d+d)), corr (2^(d+d)) X t = corr (2^(d+d)) Y t)
    (hr : ∀ i ∈ range (2^r), cnt (2^r) X i = cnt (2^r) Y i)
    (hx : Fits d d X X) (hy : ¬ Fits d d Y Y) : r+2 ≤ 2*d := by
  have h : BinarySeparation.sameData (d+d) r X Y := ⟨a,b,hc,hr⟩
  rw [two_mul]
  exact precision_of_counts (by omega) h.1 h.2.1 h.2.2.2 hx hy

end HT01.Sharp

/-! Sharp existence and impossibility. -/
namespace HT01.Sharp

open Finset BinaryTiles DyadicLift

theorem trial_from_shift {p v : ℕ} {B S₀ S₁ : Words} (hp : 1 ≤ p)
    (h : Shift p v B S₀ S₁) : Trial (p+4) := by
  obtain ⟨hv, hw⟩ := h.holes v h.special
  obtain ⟨Q,R,hi⟩ := inner_all hp
  obtain ⟨E,eb,em,eprof⟩ := shifted_zero hp hv hw hi
  obtain ⟨U,V,ub,vb,uv,either,both⟩ := shifted_panels h
  obtain ⟨P,pb,pm,pprof,gain⟩ := central_rows hp
  have fe : Frame (2*p+3) (p+2) E U P V (augmented p v) := by
    refine ⟨eb,ub,pb,vb,em,pm,uv,?_,?_,?_,?_,?_,gain⟩
    · intro y hy
      obtain ⟨a,b⟩ := aug_whole hv hw hy
      exact ⟨a,by omega⟩
    · rw [show ((p+2 : ℕ) : ℤ)-2 = p by omega]
      exact eprof
    · rw [show ((p+2 : ℕ) : ℤ) = (p : ℤ)+2 by omega]
      exact pprof
    · rw [show ((p+2 : ℕ) : ℤ)-1 = (p : ℤ)+1 by omega]
      exact either
    · rw [show ((p+2 : ℕ) : ℤ)-1 = (p : ℤ)+1 by omega]
      exact both
  exact trial_of_frame (by omega) (by omega) fe

theorem trial_all {d : ℕ} (hd : 4 ≤ d) : Trial d := by
  rcases eq_or_lt_of_le hd with rfl|h
  · exact trial_four
  obtain ⟨p,hp,rfl⟩ : ∃ p : ℕ, 1 ≤ p ∧ d = p+4 := ⟨d-4,by omega,by omega⟩
  by_cases hf : p = 4
  · subst p
    obtain ⟨v,B,S₀,S₁,hs⟩ := shift_four
    exact trial_from_shift hp hs
  by_cases hl : p < 7
  · obtain ⟨B,S₀,S₁,hb⟩ := small_pairs hp hl hf
    exact trial_from_pairing hp hb
  by_cases hk : ∃ k : ℕ, p+4 = 2^k
  · obtain ⟨v,B,S₀,S₁,hs⟩ := shift_large (by omega : 7 ≤ p) hk
    exact trial_from_shift hp hs
  exact trial_of_not_power (by omega) (fun k he => hk ⟨k,he⟩)

theorem extremal_bound {d : ℕ} {X : Words} (hd : 0 < d)
    (hx : X ⊆ range (2^(d+d))) (ht : 3*4^d/4 - ((2*d).choose d)/2 < X.card) :
    Fits d d X X := by
  by_contra h
  have hle := largest_bad (profile_closed _ _) (mt (fits_iff hx hx).mpr h)
  rw [profile_card hx,barrier_size hd] at hle
  omega

end HT01.Sharp

theorem Conjectures.TriangleLogSaving.HomometricBalancedThreshold : (by
  classical
  exact ∀ d r t : ℕ,
    let M := 4^d
    let I := Finset.range M
    let T := 3*M/4 - Nat.choose (2*d) d / 2
    let cnt := fun (X : Finset ℕ) (j : ℕ) =>
      (X.filter fun x => x % 2^r = j).card
    let cor := fun (X : Finset ℕ) (h : ℕ) =>
      (X.filter fun x => (x+h) % M ∈ X).card
    let tile := fun X : Finset ℕ =>
      ∃ A B : Finset ℕ, A ⊆ X ∧ B ⊆ X ∧ A.card = 2^d ∧ B.card = 2^d ∧
        (A ×ˢ B).image (fun z => (z.1+z.2) % M) = I
    0 < d → T ≤ t →
      ((∃ X Y : Finset ℕ, X ⊆ I ∧ Y ⊆ I ∧ X.card = t ∧ Y.card = t ∧
        (∀ j ∈ Finset.range (2^r), cnt X j = cnt Y j) ∧
        (∀ h ∈ I, cor X h = cor Y h) ∧ tile X ∧ ¬ tile Y) ↔
        4 ≤ d ∧ t = T ∧ r+2 ≤ 2*d)) := by
  classical
  intro d r t
  dsimp only
  intro hd ht
  have period : 4^d = 2^(d+d) := by rw [pow_add, ← mul_pow]; rfl
  constructor
  · rintro ⟨X,Y,a,b,_,sy,hr,hc,hx,hy⟩
    rw [period] at a b hx hy hc
    have tx := (HT01.fits_image d X).mpr hx
    have ty := mt (HT01.fits_image d Y).mp hy
    have hsize := ht.trans sy.ge
    refine ⟨?_,?_,HT01.Sharp.precision hd a b hc hr tx ty⟩
    · by_contra! h
      exact ty (HT01.Sharp.fits_of_corr_small hd (by omega) a b hc hsize tx)
    · have := mt (HT01.Sharp.extremal_bound hd b) ty
      omega
  · rintro ⟨hd',rfl,hr⟩
    obtain ⟨X,Y,sd,hx,hy,tx,ty⟩ := HT01.Sharp.trial_all hd'
    have h := DyadicLift.coarsen_cnt (q := 2^r) (by positivity : 0 < 2^(d+d-2))
      (pow_dvd_pow _ (by omega)) sd.2.2.2
    refine ⟨X,Y,?_,?_,hx,hy,h,?_,?_,?_⟩
    · rw [period]
      exact sd.1
    · rw [period]
      exact sd.2.1
    · rw [period]
      exact sd.2.2.1
    · rw [period]
      exact (HT01.fits_image d X).mp tx
    · rw [period]
      exact mt (HT01.fits_image d Y).mpr ty
