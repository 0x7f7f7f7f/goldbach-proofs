import Mathlib
import Conjectures.TriangleLogSaving.Ht01.HTInterface

/-
The author reuses DyadicLift.corr, cnt_fibers and coarsen_cnt together
with BinarySeparation.sameData and same_size from their earlier personal
work DyadicSeparation.
-/

open Finset
open scoped Classical

namespace DyadicLift

def corr (m : ℕ) (X : Finset ℕ) (h : ℕ) : ℕ :=
  (X.filter fun x => (x+h) % m ∈ X).card

end DyadicLift

namespace HT01

open Finset DyadicLift

/-!
The fixed set occupies whole residue classes. Reversing the orientation
of a directed edge preserves the shift after reflection of both endpoints.
For mixed edges the count depends only on the mobile row sizes.
-/

def move (m h x : ℕ) : ℕ := (x+h) % m
def cross (m : ℕ) (A B : Words) (h : ℕ) : ℕ :=
  (A.filter fun x => move m h x ∈ B).card
def Saturated (m q : ℕ) (A : Words) : Prop :=
  ∀ x < m, ∀ y < m, x % q = y % q → (x ∈ A ↔ y ∈ A)

variable {m q x y h : ℕ} {A B C : Words}

theorem negAt_zero (hx : x < m) : (x + negAt m x) % m = 0 := by
  unfold negAt
  rw [Nat.add_mod_mod, Nat.add_sub_of_le hx.le, Nat.mod_self]

theorem negAt_unique (hx : x < m) (hy : y < m)
    (e : (x+y) % m = 0) : y = negAt m x := by
  have eq : x + y ≡ x + negAt m x [MOD m] := e.trans (negAt_zero hx).symm
  exact (Nat.ModEq.add_left_cancel' x eq).eq_of_lt_of_lt hy (Nat.mod_lt _ (by omega))

theorem negAt_twice (hx : x < m) : negAt m (negAt m x) = x := by
  symm
  apply negAt_unique (Nat.mod_lt _ (by omega)) hx
  rw [Nat.add_comm]
  exact negAt_zero hx

theorem move_negAt (hx : x < m) (h : ℕ) :
    move m h (negAt m (move m h x)) = negAt m x := by
  have hm : 0 < m := by omega
  apply negAt_unique hx (Nat.mod_lt _ hm)
  unfold move
  rw [Nat.add_mod_mod, Nat.add_comm (negAt m _) h, ← Nat.add_assoc, ← Nat.mod_add_mod]
  exact negAt_zero (Nat.mod_lt _ hm)

theorem move_back (hx : x < m) (hh : h ≤ m) :
    move m (m-h) (move m h x) = x := by
  unfold move
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_sub_of_le hh, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

theorem cross_reverse (ha : A ⊆ range m) (hb : B ⊆ range m) (hh : h ≤ m) :
    cross m A B h = cross m B A (m-h) := by
  have back {x : ℕ} (hx : x ∈ B) : move m h (move m (m-h) x) = x := by
    simpa only [Nat.sub_sub_self hh] using
      move_back (mem_range.mp (hb hx)) (Nat.sub_le m h)
  unfold cross
  refine card_nbij' (move m h) (move m (m-h)) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx, hxy⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxy, (move_back (mem_range.mp (ha hx)) hh).symm ▸ hx⟩
  · intro y hy
    obtain ⟨hy, hyx⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hyx, (back hy).symm ▸ hy⟩
  · intro x hx
    exact move_back (mem_range.mp (ha (mem_filter.mp hx).1)) hh
  · intro y hy
    exact back (mem_filter.mp hy).1

/-- Count the starting points row by row. Moving any element of a row
lands in the same row as moving its canonical representative. -/
theorem cross_by_rows (hm : 0 < m) (hq : 0 < q) (dvd : q ∣ m)
    (hb : B ⊆ range m) (hs : Saturated m q A) (h : ℕ) :
    cross m B A h =
      ∑ i ∈ (range q).filter (fun i => move m h i ∈ A), cnt q B i := by
  let row := fun x : ℕ => x % m % q
  have same (x : ℕ) : move m h x ∈ A ↔ move m h (row x) ∈ A := by
    refine hs _ (Nat.mod_lt _ hm) _ (Nat.mod_lt _ hm) ?_
    unfold move
    simp only [row, Nat.mod_mod_of_dvd _ dvd, Nat.mod_add_mod]
  have maps : (↑(B.filter fun x => move m h x ∈ A) : Set ℕ).MapsTo
      row ((range q).filter fun i => move m h i ∈ A) := by
    intro x hx
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), (same x).mp (mem_filter.mp hx).2⟩
  rw [cross, card_eq_sum_card_fiberwise maps]
  refine sum_congr rfl ?_
  intro i hi
  unfold cnt
  apply congrArg Finset.card
  ext x
  simp only [mem_filter]
  have row_eq (hx : x ∈ B) : row x = x % q := by
    unfold row
    rw [Nat.mod_eq_of_lt (mem_range.mp (hb hx))]
  constructor
  · rintro ⟨⟨hx, _⟩, he⟩
    exact ⟨hx, (row_eq hx).symm.trans he⟩
  · rintro ⟨hx, he⟩
    have hr := (row_eq hx).trans he
    refine ⟨⟨hx, (same x).mpr ?_⟩, hr⟩
    rw [hr]
    exact (mem_filter.mp hi).2

/-- Reflect endpoints and reverse their order, keeping the directed shift h. -/
theorem corr_reflect (hm : 0 < m) (hb : B ⊆ range m) (h : ℕ) :
    corr m (B.image (negAt m)) h = corr m B h := by
  have unreflect {x : ℕ} (hx : x ∈ B.image (negAt m)) : negAt m x ∈ B := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    rwa [negAt_twice (mem_range.mp (hb hy))]
  have bounded {x : ℕ} (hx : x ∈ B.image (negAt m)) : x < m := by
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    exact Nat.mod_lt _ hm
  let J := fun x => negAt m (move m h x)
  have inv {x : ℕ} (hx : x < m) : J (J x) = x := by
    unfold J
    rw [move_negAt hx, negAt_twice hx]
  change cross m (B.image (negAt m)) (B.image (negAt m)) h = cross m B B h
  unfold cross
  refine card_nbij' J J ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx, hy⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨unreflect hy, ?_⟩
    rw [show move m h (J x) = negAt m x from move_negAt (bounded hx) h]
    exact unreflect hx
  · intro x hx
    obtain ⟨hx, hy⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_image_of_mem _ hy, ?_⟩
    rw [show move m h (J x) = negAt m x from move_negAt (mem_range.mp (hb hx)) h]
    exact mem_image_of_mem _ hx
  · intro x hx
    exact inv (bounded (mem_filter.mp hx).1)
  · intro x hx
    exact inv (mem_range.mp (hb (mem_filter.mp hx).1))

private theorem cross_union_left (dis : Disjoint A B) (C : Words) (m h : ℕ) :
    cross m (A ∪ B) C h = cross m A C h + cross m B C h := by
  unfold cross
  rw [filter_union]
  exact card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _))

private theorem cross_union_right (dis : Disjoint A B) (C : Words) (m h : ℕ) :
    cross m C (A ∪ B) h = cross m C A h + cross m C B h := by
  unfold cross
  simp only [mem_union, filter_or]
  apply card_union_of_disjoint
  exact disjoint_left.mpr fun _ ha hb =>
    disjoint_left.mp dis (mem_filter.mp ha).2 (mem_filter.mp hb).2

theorem corr_union (dis : Disjoint A B) (m h : ℕ) :
    corr m (A ∪ B) h =
      corr m A h + corr m B h + cross m A B h + cross m B A h := by
  change cross m (A ∪ B) (A ∪ B) h =
    cross m A A h + cross m B B h + cross m A B h + cross m B A h
  rw [cross_union_left dis, cross_union_right dis, cross_union_right dis]
  ac_rfl

/-- Keep whole rows stationary and reflect the remaining points.
Equality of mobile row counts preserves both mixed contributions. -/
theorem stationary_switch (hm : 0 < m) (hq : 0 < q) (dvd : q ∣ m)
    (ha : A ⊆ range m) (hb : B ⊆ range m) (hs : Saturated m q A)
    (dis : Disjoint A B) (dis' : Disjoint A (B.image (negAt m)))
    (row : ∀ i ∈ range q, cnt q (B.image (negAt m)) i = cnt q B i) :
    ∀ h ∈ range m,
      corr m (A ∪ B.image (negAt m)) h = corr m (A ∪ B) h := by
  have href : B.image (negAt m) ⊆ range m := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mod_lt _ hm)
  have mixed (k : ℕ) : cross m (B.image (negAt m)) A k = cross m B A k := by
    rw [cross_by_rows hm hq dvd href hs, cross_by_rows hm hq dvd hb hs]
    exact sum_congr rfl fun i hi => row i (mem_filter.mp hi).1
  intro h hh
  have le := (mem_range.mp hh).le
  rw [corr_union dis', corr_union dis, corr_reflect hm hb,
    cross_reverse ha href le, cross_reverse ha hb le, mixed, mixed]

end HT01

namespace BinarySeparation

open Finset DyadicLift

def sameData (n r : ℕ) (X Y : Finset ℕ) : Prop :=
  X ⊆ range (2^n) ∧ Y ⊆ range (2^n) ∧
  (∀ h ∈ range (2^n), corr (2^n) X h = corr (2^n) Y h) ∧
  (∀ i ∈ range (2^r), cnt (2^r) X i = cnt (2^r) Y i)

end BinarySeparation

/-! Reflection on four-point rows. -/
namespace HT01

open Finset DyadicLift

variable {l q r y : ℕ} {R S : Rows} {A B : Words}

def RowBound (l : ℕ) (R : Rows) : Prop :=
  ∀ r < 2^l, R r ⊆ range 4

def tag4 (A : Words) : ℕ := A.card % 4

def MatchAt (l : ℕ) (f : ℕ → ℕ) (R : Rows) : Prop :=
  ∀ r < 2^l, tag4 (R (f r)) = tag4 (R r)

def fixed4 (A : Words) : Words := if A.card = 4 then range 4 else ∅
def mobile4 (A : Words) : Words := if A.card = 4 then ∅ else A
def highNeg (r : ℕ) : ℕ → ℕ := if r = 0 then negAt 4 else revBits 2

def shape (f : ℕ → ℕ) (R : Rows) : Rows :=
  fun r => fixed4 (R r) ∪ mobile4 (R (f r))

def actual (l : ℕ) (R : Rows) : Rows :=
  fun r => fixed4 (R r) ∪
    (mobile4 (R (negAt (2^l) r))).image (highNeg r)

private theorem row_neg_lt (hq : 0 < q) (r : ℕ) : negAt q r < q :=
  Nat.mod_lt _ hq

private theorem row_neg_pos (hq : 0 < q) (hr : 0 < r) : negAt q r = q-r :=
  Nat.mod_eq_of_lt (by omega)

/-- A borrow occurs exactly when the low residue is nonzero. -/
theorem negAt_row (hq : 0 < q) (hr : r < q) (hy : y < 4) :
    negAt (4*q) (q*y+r) = q * highNeg r y + negAt q r := by
  by_cases hz : r = 0
  · subst r
    by_cases hy0 : y = 0
    · subst y
      simp [negAt, highNeg]
    have hpos : 0 < y := by omega
    rw [highNeg, ite_eq_left rfl, add_zero, row_neg_pos (by positivity) (mul_pos hq hpos),
      row_neg_pos (by decide) hpos, show negAt q 0 = 0 by simp [negAt], add_zero,
      Nat.mul_sub, Nat.mul_comm q 4]
  · rw [highNeg, ite_eq_right hz, row_neg_pos (by positivity) (by omega),
      row_neg_pos hq (by omega)]
    unfold revBits
    interval_cases y <;> norm_num <;> omega

theorem tree_highNeg (r : ℕ) : Tree 2 (highNeg r) := by
  unfold highNeg
  split
  · exact tree_neg 2
  · exact tree_rev 2

private theorem highNeg_negAt (hr : r < q) : highNeg (negAt q r) = highNeg r := by
  have zero : negAt q r = 0 ↔ r = 0 := by
    constructor
    · intro h
      have ht := negAt_twice hr
      rw [h, show negAt q 0 = 0 by simp [negAt]] at ht
      exact ht.symm
    · rintro rfl
      simp [negAt]
  simp only [highNeg, zero]

theorem fixed4_subset (A : Words) : fixed4 A ⊆ range 4 := by
  unfold fixed4
  split <;> simp

theorem mobile4_subset (ha : A ⊆ range 4) : mobile4 A ⊆ range 4 := by
  unfold mobile4
  split
  · exact empty_subset _
  · exact ha

theorem mobile4_card (ha : A ⊆ range 4) : (mobile4 A).card = tag4 A := by
  by_cases h : A.card = 4
  · simp [tag4, mobile4, h]
  · have hc : A.card ≤ 4 := by simpa using card_le_card ha
    rw [mobile4, ite_eq_right h, tag4, Nat.mod_eq_of_lt (by omega)]

theorem fixed4_union_mobile4 (ha : A ⊆ range 4) : fixed4 A ∪ mobile4 A = A := by
  by_cases h : A.card = 4
  · have e := eq_of_subset_of_card_le ha (by simp [h])
    simp only [fixed4, mobile4, ite_eq_left h, union_empty]
    exact e.symm
  · simp [fixed4, mobile4, h]

/-- One may ignore the high-digit action for the profile calculation alone. -/
theorem actual_sort (a : RowBound l R) :
    sortBits (2+l) (pack l (actual l R)) =
    sortBits (2+l) (pack l (shape (negAt (2^l)) R)) := by
  apply sortBits_pack_congr
  intro r _
  have hb := mobile4_subset (a _ (row_neg_lt (by positivity) r))
  by_cases h : (R r).card = 4
  · simp only [actual, shape, fixed4, ite_eq_left h]
    have hsub : (mobile4 (R (negAt (2^l) r))).image (highNeg r) ⊆ range 4 :=
      (tree_highNeg r).image_subset hb
    rw [Finset.union_eq_left.mpr hsub, Finset.union_eq_left.mpr hb]
  · simp only [actual, shape, fixed4, ite_eq_right h, empty_union]
    exact (tree_highNeg r).image_sort hb

private def reflectedRows (l : ℕ) (S : Rows) : Rows :=
  fun r => (S (negAt (2^l) r)).image (highNeg r)

/-- Packing the arithmetic reflection of rows is the same as reflecting
the packed words in the full cyclic group. -/
private theorem pack_reflectedRows (a : RowBound l S) :
    pack l (reflectedRows l S) = (pack l S).image (negAt (2^(2+l))) := by
  have hq : 0 < 2^l := by positivity
  have hm : 2^(2+l) = 4 * 2^l := pow_add 2 2 l
  ext x
  constructor
  · intro hx
    have hr := Nat.mod_lt x hq
    have hn := row_neg_lt hq (x % 2^l)
    have hrow := pack_div_mod.mp hx
    unfold reflectedRows at hrow
    obtain ⟨y, hy, he⟩ := mem_image.mp hrow
    refine mem_image.mpr ⟨2^l*y + negAt (2^l) (x % 2^l), (pack_mem hn).mpr hy, ?_⟩
    rw [hm, negAt_row hq hn (mem_range.mp (a _ hn hy)),
      highNeg_negAt hr, negAt_twice hr, he, Nat.div_add_mod]
  · intro hx
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
    have hr := Nat.mod_lt w hq
    have hw' := pack_div_mod.mp hw
    have hy := mem_range.mp (a _ hr hw')
    have eq := negAt_row hq hr hy
    rw [Nat.div_add_mod] at eq
    rw [hm, eq, pack_mem (row_neg_lt hq _), reflectedRows, negAt_twice hr, highNeg_negAt hr]
    exact mem_image_of_mem _ hw'

private theorem pack_row_union (l : ℕ) (R S : Rows) :
    pack l (fun i => R i ∪ S i) = pack l R ∪ pack l S := by
  ext x
  rw [mem_union, pack_div_mod, pack_div_mod, pack_div_mod, mem_union]

private theorem pack_split_rows (a : RowBound l R) :
    pack l R = pack l (fun i => fixed4 (R i)) ∪ pack l (fun i => mobile4 (R i)) := by
  rw [← pack_row_union]
  ext x
  rw [pack_div_mod, pack_div_mod, fixed4_union_mobile4 (a _ (Nat.mod_lt x (by positivity)))]

private theorem pack_fixed_saturated (l : ℕ) (R : Rows) :
    Saturated (2^(2+l)) (2^l) (pack l (fun i => fixed4 (R i))) := by
  have bound {x : ℕ} (hx : x < 2^(2+l)) : x / 2^l ∈ range 4 := by
    rw [mem_range, Nat.div_lt_iff_lt_mul (by positivity)]
    rw [pow_add] at hx
    exact hx
  intro x hx y hy hxy
  rw [pack_div_mod, pack_div_mod, hxy]
  unfold fixed4
  split
  · exact iff_of_true (bound hx) (bound hy)
  · simp

/-- The tag vanishes on every fixed row. Hence any family with these
row sizes packs disjointly from the fixed part. -/
private theorem pack_fixed_disjoint
    (h : ∀ r < 2^l, (S r).card = tag4 (R r)) :
    Disjoint (pack l (fun i => fixed4 (R i))) (pack l S) := by
  rw [disjoint_left]
  intro x hx hy
  have hf := pack_div_mod.mp hx
  have hs := pack_div_mod.mp hy
  have he : (R (x % 2^l)).card = 4 := by
    by_contra hn
    simp [fixed4, hn] at hf
  have hc := h _ (Nat.mod_lt x (by positivity))
  rw [tag4, he] at hc
  have hempty : S (x % 2^l) = ∅ := card_eq_zero.mp hc
  simp [hempty] at hs

private theorem cnt_disjoint_union (dis : Disjoint A B) (q r : ℕ) :
    cnt q (A ∪ B) r = cnt q A r + cnt q B r := by
  unfold cnt
  rw [filter_union]
  exact card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _))

/-- Matching the row sizes modulo four suffices because full and empty
rows contribute no mobile points. -/
theorem row_switch (a : RowBound l R) (b : MatchAt l (negAt (2^l)) R) :
    BinarySeparation.sameData (2+l) l (pack l (actual l R)) (pack l R) := by
  let F : Rows := fun i => fixed4 (R i)
  let G : Rows := fun i => mobile4 (R i)
  let H := reflectedRows l G
  have hq : 0 < 2^l := by positivity
  have hm : 0 < 2^(2+l) := by positivity
  have hd : 2^l ∣ 2^(2+l) := ⟨2^2, by rw [pow_add, Nat.mul_comm]⟩
  have hb : RowBound l G := fun i hi => mobile4_subset (a i hi)
  have hF : pack l F ⊆ range (2^(2+l)) :=
    pack_range (t := 2) fun i _ => fixed4_subset (R i)
  have hG : pack l G ⊆ range (2^(2+l)) := pack_range (t := 2) hb
  have hN : (pack l G).image (negAt (2^(2+l))) ⊆ range (2^(2+l)) :=
    (tree_neg (2+l)).image_subset hG
  have hg : ∀ i < 2^l, (G i).card = tag4 (R i) :=
    fun i hi => mobile4_card (a i hi)
  have hh : ∀ i < 2^l, (H i).card = tag4 (R i) := by
    intro i hi
    have hn := row_neg_lt hq i
    change ((G (negAt (2^l) i)).image (highNeg i)).card = _
    rw [card_image_of_injOn, hg _ hn, b _ hi]
    exact fun _ hx _ hy => (tree_highNeg i).inj (hb _ hn hx) (hb _ hn hy)
  have him : pack l H = (pack l G).image (negAt (2^(2+l))) := pack_reflectedRows hb
  have orig : pack l R = pack l F ∪ pack l G := pack_split_rows a
  have target : pack l (actual l R) =
      pack l F ∪ (pack l G).image (negAt (2^(2+l))) := by
    rw [← him]
    exact pack_row_union l F H
  have dis : Disjoint (pack l F) (pack l G) := pack_fixed_disjoint hg
  have dis' : Disjoint (pack l F) ((pack l G).image (negAt (2^(2+l)))) := by
    rw [← him]
    exact pack_fixed_disjoint hh
  have rows : ∀ i ∈ range (2^l),
      cnt (2^l) ((pack l G).image (negAt (2^(2+l)))) i = cnt (2^l) (pack l G) i := by
    intro i hi
    have hr := mem_range.mp hi
    rw [← him, pack_cnt hr, pack_cnt hr, hh _ hr, hg _ hr]
  rw [BinarySeparation.sameData, target, orig]
  refine ⟨union_subset hF hN, union_subset hF hG,
    stationary_switch hm hq hd hF hG (pack_fixed_saturated l R) dis dis' rows, ?_⟩
  intro i hi
  rw [cnt_disjoint_union dis', cnt_disjoint_union dis, rows i hi]

end HT01

/-! Four low sections of the extremal binary lift. -/
namespace HT01

open Finset BinaryTiles

def viewRows (l : ℕ) (R : Rows) : Words :=
  sortBits (2+l) (pack l R)

def Gain (n j : ℕ) (X : Words) : Prop :=
  ∃ x ∈ sortBits n X, j ≤ wt n x

structure Frame (l k : ℕ) (E U P V : Rows) (Z : Words) : Prop where
  eb : RowBound l E
  ub : RowBound l U
  pb : RowBound l P
  vb : RowBound l V
  em : MatchAt l (negAt (2^l)) E
  pm : MatchAt l (revBits l) P
  uv : ∀ r < 2^l, tag4 (U r) = tag4 (V r)
  layer : ∀ y ∈ Z, y < 2^(2+l) ∧ wt (2+l) y + 1 = k
  eprof : viewRows l E = ball (2+l) ((k : ℤ)-2) ∪ Z
  pprof : viewRows l P = ball (2+l) (k : ℤ)
  either : viewRows l U ∪ viewRows l V = ball (2+l) ((k : ℤ)-1)
  both : viewRows l U ∩ viewRows l V = ball (2+l) ((k : ℤ)-1) \ Z
  gain : Gain (2+l) (k+1) (pack l (shape (revBits l) P))

def four (l : ℕ) (E U P V : Rows) : ℕ → Rows
  | 0 => E
  | 1 => U
  | 2 => P
  | _ => fun x => V (revBits l x)

def quad (l : ℕ) (E U P V : Rows) : Rows :=
  fun r => four l E U P V (r % 4) (r / 4)

def parityRows (R : Rows) : Rows :=
  fun r => if r % 2 = 0 then R (r/2) else range 4

variable {l k n y r x i : ℕ} {R S E U P V : Rows} {X Z : Words}

/-- Packing ignores all rows outside the prescribed interval. -/
theorem pack_agree (h : ∀ x < 2^l, R x = S x) : pack l R = pack l S := by
  ext x
  rw [pack_div_mod, pack_div_mod, h _ (Nat.mod_lt _ (by positivity))]

/-- Split off the low two digits, even when the rows were not built as a quad. -/
theorem pack_slices (l : ℕ) (R : Rows) :
    pack (l+2) R = pack 2 (fun i => pack l (fun x => R (4*x+i))) := by
  simp only [pack]
  apply congrArg₂ merge <;> apply congrArg₂ merge <;> apply congrArg (pack l) <;>
    funext x <;> exact congrArg R (by omega)

theorem quad_at (hi : i < 4) (x : ℕ) :
    quad l E U P V (4*x+i) = four l E U P V i x := by
  rw [quad, show (4*x+i) % 4 = i by omega, show (4*x+i)/4 = x by omega]

theorem pack_quad (l : ℕ) (E U P V : Rows) :
    pack (l+2) (quad l E U P V) =
    pack 2 (fun r => pack l (four l E U P V r)) := by
  rw [pack_slices]
  apply pack_agree
  intro i hi
  apply pack_agree
  intro x _
  exact quad_at hi x

theorem slice_neg_zero (hx : x < 2^l) :
    negAt (2^(l+2)) (4*x+0) = 4*negAt (2^l) x + 0 := by
  have h : 2*x < 2^(l+1) := by rw [pow_succ]; omega
  rw [show 4*x+0 = 2*(2*x) by omega, negAt_even h, negAt_even hx]
  omega

theorem slice_neg_pos (hx : x < 2^l) (hp : 0 < i) (hi : i < 4) :
    negAt (2^(l+2)) (4*x+i) = 4*revBits l x + (4-i) := by
  unfold negAt revBits
  rw [pow_add, show 2^2 = 4 by decide, Nat.mod_eq_of_lt (by omega)]
  omega

theorem slice_cases (hr : r < 2^(l+2)) :
    ∃ x < 2^l, ∃ i < 4, r = 4*x+i := by
  rw [pow_add, show 2^2 = 4 by decide] at hr
  exact ⟨r/4, by omega, r % 4, by omega, by omega⟩

theorem Frame.quad_bound (a : Frame l k E U P V Z) :
    RowBound (l+2) (quad l E U P V) := by
  intro r hr
  obtain ⟨x, hx, i, hi, rfl⟩ := slice_cases hr
  rw [quad_at hi]
  interval_cases i
  · exact a.eb x hx
  · exact a.ub x hx
  · exact a.pb x hx
  · exact a.vb _ ((tree_rev l).maps hx)

theorem Frame.quad_match (a : Frame l k E U P V Z) :
    MatchAt (l+2) (negAt (2^(l+2))) (quad l E U P V) := by
  intro r hr
  obtain ⟨x, hx, i, hi, rfl⟩ := slice_cases hr
  rw [quad_at hi]
  interval_cases i
  · rw [slice_neg_zero hx, quad_at (by decide : 0 < 4)]
    exact a.em x hx
  · rw [slice_neg_pos hx (by decide : 0 < 1) (by decide), quad_at (by decide : 4-1 < 4)]
    change tag4 (V (revBits l (revBits l x))) = tag4 (U x)
    rw [revBits_twice hx, a.uv x hx]
  · rw [slice_neg_pos hx (by decide : 0 < 2) (by decide), quad_at (by decide : 4-2 < 4)]
    exact a.pm x hx
  · rw [slice_neg_pos hx (by decide : 0 < 3) (by decide), quad_at (by decide : 4-3 < 4)]
    exact a.uv _ ((tree_rev l).maps hx)

/-- A nonempty section always contributes a zero word to its sorted profile. -/
theorem zero_mem_sortBits (n : ℕ) (h : X.Nonempty) : 0 ∈ sortBits n X := by
  induction n generalizing X with
  | zero => simp [sortBits, h]
  | succ n ih =>
    change 2*0+0 ∈ sortBits (n+1) X
    rw [sortBits, mem_merge_zero, mem_union]
    have e := sections_card X
    have p := card_pos.mpr h
    by_cases u : 0 < (sectionAt X 0).card
    · exact .inl (ih (card_pos.mp u))
    · exact .inr (ih (card_pos.mp (by omega)))

/-- A gain survives packing into any one low section, with the same threshold. -/
theorem gain_pack {j : ℕ} (hi : i < 2^l) (g : Gain n j (R i)) :
    Gain (n+l) j (pack l R) := by
  obtain ⟨y, hy, hw⟩ := g
  have h : (col l n y R).Nonempty := ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, hy⟩⟩
  have hz : 0 < 2^l := by positivity
  refine ⟨2^l*y+0, (sortBits_pack hz).mpr (zero_mem_sortBits l h), ?_⟩
  rw [wt_pack hz (mem_range.mp (sortBits_range n _ hy))]
  omega

theorem gain_four {j : ℕ} (hi : i < 4) (g : Gain n j (R i)) :
    Gain (n+2) j (pack 2 R) :=
  gain_pack (l := 2) hi g

/-- The middle section undergoes reversal in the parent switch. -/
theorem pack_shape_middle (l : ℕ) (E U P V : Rows) :
    pack l (fun x => shape (negAt (2^(l+2))) (quad l E U P V) (4*x+2)) =
      pack l (shape (revBits l) P) := by
  apply pack_agree
  intro x hx
  unfold shape
  rw [slice_neg_pos hx (by decide : 0 < 2) (by decide),
    quad_at (by decide : 2 < 4), quad_at (by decide : 4-2 < 4)]
  rfl

theorem Frame.quad_gain (a : Frame l k E U P V Z) :
    Gain (2+(l+2)) (k+1) (pack (l+2) (shape (negAt (2^(l+2))) (quad l E U P V))) := by
  rw [pack_slices, ← Nat.add_assoc]
  apply gain_four (by decide : 2 < 4)
  rw [pack_shape_middle]
  exact a.gain

/-- Cardinalities of the possible two-bit balls, including the empty ball. -/
def count2 (j : ℤ) : ℕ :=
  if j < 0 then 0 else if j = 0 then 1 else if j = 1 then 3 else 4

theorem ball_two (j : ℤ) : ball 2 j = range (count2 j) := by
  have table : ∀ x ∈ range 4, wt 2 x = if x = 0 then 0 else if x = 3 then 2 else 1 := by
    decide +kernel
  ext x
  rw [ball, mem_filter, mem_range, mem_range, show 2^2 = 4 by decide]
  by_cases hx : x < 4
  · rw [table _ (mem_range.mpr hx)]
    unfold count2
    split_ifs <;> omega
  · unfold count2
    split_ifs <;> omega

theorem sortBits_four_count {j : ℤ} (h : X ⊆ range 4) (he : X.card = count2 j) :
    sortBits 2 X = ball 2 j := by
  have hn : X.card ≠ 2 := by
    rw [he]
    unfold count2
    split_ifs <;> decide
  rw [sortBits_two h hn, he, ball_two]

/-- Count the four low sections meeting a fixed high word. -/
theorem col_card_four (n y : ℕ) (S : Rows) :
    (col 2 n y S).card =
      (if y ∈ sortBits n (S 0) then 1 else 0) +
      (if y ∈ sortBits n (S 1) then 1 else 0) +
      (if y ∈ sortBits n (S 2) then 1 else 0) +
      (if y ∈ sortBits n (S 3) then 1 else 0) := by
  rw [col, show 2^2 = 4 by decide, card_filter,
    sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, zero_add]

theorem count_join (X Y : Words) (y : ℕ) :
    (if y ∈ X then 1 else 0) + (if y ∈ Y then 1 else 0) =
    (if y ∈ X ∪ Y then 1 else 0) + (if y ∈ X ∩ Y then 1 else 0) := by
  by_cases hx : y ∈ X <;> by_cases hy : y ∈ Y <;> simp [hx, hy]

/-- The exception at weight k-1 moves one contribution between the two pairs. -/
theorem frame_column_count (a : Frame l k E U P V Z) (hy : y < 2^(2+l)) :
    (col 2 (2+l) y (fun i => pack l (four l E U P V i))).card =
      count2 ((k : ℤ) - wt (2+l) y) := by
  rw [col_card_four]
  change (if y ∈ viewRows l E then 1 else 0) + (if y ∈ viewRows l U then 1 else 0) +
    (if y ∈ viewRows l P then 1 else 0) +
    (if y ∈ viewRows l (fun x => V (revBits l x)) then 1 else 0) = _
  have rev : viewRows l (fun x => V (revBits l x)) = viewRows l V :=
    (tree_rev l).rows_sort V 2
  have shuffle (b c d e : ℕ) : b+c+d+e = b+d+(c+e) := by omega
  rw [rev, shuffle, count_join (viewRows l U) (viewRows l V),
    a.either, a.both, a.eprof, a.pprof]
  simp only [ball, mem_filter, mem_range, hy, true_and, mem_union, mem_sdiff]
  by_cases h : y ∈ Z
  · have hz := (a.layer y h).2
    simp only [h, or_true, not_true_eq_false, and_false, ite_true, ite_false]
    unfold count2
    split_ifs <;> omega
  · simp only [h, or_false, not_false_eq_true, and_true]
    unfold count2
    split_ifs <;> omega

theorem Frame.quad_profile (a : Frame l k E U P V Z) :
    viewRows (l+2) (quad l E U P V) = ball (2+(l+2)) (k : ℤ) := by
  rw [viewRows, pack_quad, ← Nat.add_assoc]
  apply sortBits_pack_ball
  intro y hy
  exact sortBits_four_count (filter_subset _ _) (frame_column_count a hy)

/-- Keep the lower bound used in the final lift. The four component lemmas
also apply to the small cutoffs because the ball radii are signed. -/
theorem frame_glue {Z : Words} (hk : 2 ≤ k) (a : Frame l k E U P V Z) :
    let R := quad l E U P V
    RowBound (l+2) R ∧ MatchAt (l+2) (negAt (2^(l+2))) R ∧
    viewRows (l+2) R = ball (2+(l+2)) (k : ℤ) ∧
    Gain (2+(l+2)) (k+1)
      (pack (l+2) (shape (negAt (2^(l+2))) R)) := by
  have _ := hk
  exact ⟨a.quad_bound, a.quad_match, a.quad_profile, a.quad_gain⟩

end HT01

namespace DyadicLift

theorem cnt_fibers {m q : ℕ} (hm : 0 < m) (hd : q ∣ m) (X : Finset ℕ) (r : ℕ) :
    cnt q X r = ∑ i ∈ (range m).filter (fun i => i % q = r), cnt m X i := by
  have hmaps : (↑(X.filter fun x => x % q = r) : Set ℕ).MapsTo
      (fun x => x % m) ((range m).filter fun i => i % q = r) := by
    intro x hx
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt x hm),
      (Nat.mod_mod_of_dvd x hd).trans (mem_filter.mp hx).2⟩
  rw [cnt, card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl ?_
  intro i hi
  unfold cnt
  apply congrArg Finset.card
  ext x
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨hx, _⟩, he⟩
    exact ⟨hx, he⟩
  · rintro ⟨hx, he⟩
    refine ⟨⟨hx, ?_⟩, he⟩
    rw [← Nat.mod_mod_of_dvd x hd, he]
    exact (mem_filter.mp hi).2

theorem coarsen_cnt {m q : ℕ} {X Y : Finset ℕ} (hm : 0 < m) (hd : q ∣ m)
    (ht : ∀ i ∈ range m, cnt m X i = cnt m Y i) :
    ∀ i ∈ range q, cnt q X i = cnt q Y i := by
  intro i _
  rw [cnt_fibers hm hd, cnt_fibers hm hd]
  exact sum_congr rfl fun j hj => ht j (mem_filter.mp hj).1


end DyadicLift

namespace BinarySeparation

open DyadicLift
variable {n : ℕ} {X Y : Finset ℕ}

theorem same_size (a : X ⊆ range (2^n)) (b : Y ⊆ range (2^n))
    (hc : ∀ t ∈ range (2^n), corr (2^n) X t = corr (2^n) Y t) :
    X.card = Y.card := by
  have z {Z : Finset ℕ} (g : Z ⊆ range (2^n)) : corr (2^n) Z 0 = Z.card := by
    rw [corr,filter_true_of_mem]
    intro x hx
    simpa only [Nat.add_zero,Nat.mod_eq_of_lt (mem_range.mp (g hx))] using hx
  exact (z a).symm.trans ((hc _ (mem_range.mpr (by positivity))).trans (z b))


end BinarySeparation

/-!
# Parity completion and the original image formulation

The sole step requiring a row construction accepts the four glued-row
conditions together with the two switch lemmas at the parity extension.
-/
namespace HT01

open Finset BinaryTiles DyadicLift
open scoped Classical

variable {n d l k r : ℕ} {R : Rows} {X Y W D : Words}

def Trial (d : ℕ) : Prop :=
  ∃ X Y : Words, BinarySeparation.sameData (d+d) (d+d-2) X Y ∧
    X.card = 3*4^d/4 - ((2*d).choose d)/2 ∧
    Y.card = 3*4^d/4 - ((2*d).choose d)/2 ∧
    Fits d d X X ∧ ¬ Fits d d Y Y

theorem parity_even (R : Rows) (r : ℕ) : parityRows R (2*r) = R r := by
  rw [parityRows,ite_eq_left (by omega),show 2*r/2 = r by omega]

theorem parity_odd (R : Rows) (r : ℕ) : parityRows R (2*r+1) = range 4 := by
  rw [parityRows,ite_eq_right (by omega)]

theorem parity_bound (h : RowBound l R) : RowBound (l+1) (parityRows R) := by
  intro r hr
  rw [pow_succ] at hr
  unfold parityRows
  split
  · exact h _ (by omega)
  · exact Subset.rfl

theorem parity_match (h : MatchAt l (negAt (2^l)) R) :
    MatchAt (l+1) (negAt (2^(l+1))) (parityRows R) := by
  intro r hr
  rw [pow_succ] at hr
  have hx : r/2 < 2^l := by omega
  by_cases he : r % 2 = 0
  · rw [show r = 2*(r/2) by omega,negAt_even hx,parity_even,parity_even]
    exact h _ hx
  · rw [show r = 2*(r/2)+1 by omega,negAt_odd hx,parity_odd,parity_odd]

theorem pack_parity (l : ℕ) (R : Rows) :
    pack (l+1) (parityRows R) = merge (pack l R) (range (2^(2+l))) := by
  have full : pack l (fun _ => range 4) = range (2^(2+l)) := by
    ext x
    rw [pack_div_mod,mem_range,mem_range,pow_add, Nat.div_lt_iff_lt_mul (by positivity)]
    rfl
  rw [pack,show (fun x => parityRows R (2*x)) = R by funext x; exact parity_even R x,
    show (fun x => parityRows R (2*x+1)) = (fun _ => range 4) by funext x; exact parity_odd R x,
    full]

theorem shape_parity (R : Rows) (hr : r < 2^(l+1)) :
    shape (negAt (2^(l+1))) (parityRows R) r =
      parityRows (shape (negAt (2^l)) R) r := by
  rw [pow_succ] at hr
  have hx : r/2 < 2^l := by omega
  by_cases he : r % 2 = 0
  · rw [show r = 2*(r/2) by omega,shape,negAt_even hx,parity_even,parity_even,parity_even,shape]
  · rw [show r = 2*(r/2)+1 by omega,shape,negAt_odd hx,parity_odd,parity_odd,parity_odd]
    simp [fixed4,mobile4]

theorem pack_shape_parity (l : ℕ) (R : Rows) :
    pack (l+1) (shape (negAt (2^(l+1))) (parityRows R)) =
      merge (pack l (shape (negAt (2^l)) R)) (range (2^(2+l))) := by
  rw [← pack_parity]
  ext x
  rw [pack_div_mod,pack_div_mod,shape_parity R (Nat.mod_lt _ (by positivity))]

private theorem rank_profile (a : D ⊆ range n) :
    D ∈ profile n X ↔ rank n D ∈ sortBits n X := by
  rw [sortBits_decode (rank_bound n D),decode_rank a]

theorem profile_of_sortBits_eq (e : sortBits n X = sortBits n Y) :
    profile n X = profile n Y := by
  ext D
  by_cases h : D ⊆ range n
  · rw [rank_profile h,e,rank_profile h]
  · exact iff_of_false (fun h' => h ((profile_closed _ _).bound h'))
      (fun h' => h ((profile_closed _ _).bound h'))

private theorem profile_cut (e : sortBits n W = ball n (k : ℤ)) (a : D ⊆ range n) :
    D ∈ profile n W ↔ D.card ≤ k := by
  rw [rank_profile a,e,ball,mem_filter,mem_range,wt,decode_rank a]
  simp only [rank_bound n D,true_and,Int.ofNat_le]

theorem full_profile (n : ℕ) : profile n (range (2^n)) = (range n).powerset := by
  apply eq_of_subset_of_card_le
  · exact fun _ h => mem_powerset.mpr ((profile_closed n _).bound h)
  · rw [profile_card (Subset.rfl : range (2^n) ⊆ range (2^n)),card_powerset,card_range,card_range]

private theorem full_fork (n : ℕ) (W : Words) :
    profile (n+1) (merge W (range (2^n))) = fork n (profile n W) (range n).powerset := by
  rw [profile,merge,branch_zero,branch_one,full_profile]

/-- Filling the odd branch puts every unmarked mask in the profile. The
marked masks are exactly those whose deletion lies in the even branch. -/
theorem parity_barrier (hn : n+1 = (k+2)+(k+2)) (e : sortBits n W = ball n (k : ℤ)) :
    profile (n+1) (merge W (range (2^n))) = barrier (k+2) := by
  have sub : profile n W ⊆ (range n).powerset :=
    fun _ h => mem_powerset.mpr ((profile_closed _ _).bound h)
  rw [full_fork,fork,union_eq_right.mpr sub,inter_eq_left.mpr sub,barrier,← hn,
    Nat.add_sub_cancel]
  ext D
  simp only [mem_union,mem_powerset,mem_image,mem_filter]
  constructor
  · rintro (h | ⟨T,h,rfl⟩)
    · exact ⟨h.trans (range_mono (by omega)),Or.inr h⟩
    · have bound := (profile_closed _ _).bound h
      have hc := (profile_cut e bound).mp h
      have ho : n ∉ T := (profile_closed _ _).omit h
      rw [range_add_one,card_insert_of_notMem ho]
      exact ⟨insert_subset_insert n bound,Or.inl (by omega)⟩
  · rintro ⟨h,hc⟩
    have b : D.erase n ⊆ range n := by
      intro i hi
      obtain ⟨hneq,hi⟩ := mem_erase.mp hi
      have := mem_range.mp (h hi)
      exact mem_range.mpr (by omega)
    by_cases ho : n ∈ D
    · have hl := hc.resolve_right (fun h' => (lt_irrefl n) (mem_range.mp (h' ho)))
      refine Or.inr ⟨D.erase n,(profile_cut e b).mpr ?_,insert_erase ho⟩
      rw [card_erase_of_mem ho]
      omega
    · rw [erase_eq_of_notMem ho] at b
      exact Or.inl b

/-- One too-large even mask and the complete odd branch cover all digits. -/
theorem parity_masks (hn : n+1 = (k+2)+(k+2)) (h : Gain n (k+1) W) :
    Masks (k+2) (k+2) (profile (n+1) (merge W (range (2^n))))
      (profile (n+1) (merge W (range (2^n)))) := by
  obtain ⟨x,hx,hw⟩ := h
  have hd := (sortBits_decode (X := W) (mem_range.mp (sortBits_range _ _ hx))).mp hx
  have hfull : range n ∈ profile (n+1) (merge W (range (2^n))) := by
    rw [full_fork]
    exact fork_right n (mem_powerset.mpr Subset.rfl)
  have hplus : insert n (decode n x) ∈ profile (n+1) (merge W (range (2^n))) := by
    rw [full_fork]
    exact fork_both n hd (mem_powerset.mpr (decode_bound n x))
  have c : BinaryTiles.Closed ((k+2)+(k+2)) (profile (n+1) (merge W (range (2^n)))) := by
    rw [← hn]
    exact profile_closed _ _
  refine masks_of_cover c c hfull hplus ?_ ?_ ?_
  · rw [card_range]
    omega
  · rw [card_insert_of_notMem (decode_omit _ _)]
    exact Nat.add_le_add_right hw 1
  · rw [← hn,range_add_one]
    exact insert_subset (mem_union.mpr (Or.inr (mem_insert_self ..))) subset_union_left

private theorem pow_four (d : ℕ) : 4^d = 2^(d+d) := by
  rw [pow_add,← mul_pow]
  rfl

theorem barrier_size (hd : 0 < d) :
    (barrier d).card = 3*4^d/4 - ((2*d).choose d)/2 := by
  have h := barrier_exact hd
  have h1 : 2^(d+d-1) = 2^(d+d-2)*2 := by
    rw [← pow_succ,show d+d-2+1 = d+d-1 by omega]
  have h2 : 4^d = 2^(d+d-1)*2 := by
    rw [pow_four,← pow_succ,show d+d-1+1 = d+d by omega]
  rw [h2,h1,show 2*d = d+d by omega]
  rw [h1] at h
  omega

private theorem trial_from_masks (hd : 0 < d)
    (sd : BinarySeparation.sameData (d+d) (d+d-2) X Y)
    (hx : Masks d d (profile (d+d) X) (profile (d+d) X))
    (hy : profile (d+d) Y = barrier d) : Trial d := by
  have eq := BinarySeparation.same_size sd.1 sd.2.1 sd.2.2.1
  have size : Y.card = 3*4^d/4 - ((2*d).choose d)/2 := by
    rw [← profile_card sd.2.1,hy,barrier_size hd]
  refine ⟨X,Y,sd,eq.trans size,size,(fits_iff sd.1 sd.1).mpr hx,?_⟩
  intro hf
  have hm := hf.masks
  rw [hy] at hm
  exact barrier_bad hd hm

/-- Complete a glued array by the full odd branch, then apply the switch
and transfer its sorted profile. Both switch hypotheses are local to this array. -/
theorem trial_of_glued_rows (hk : 2 ≤ k) (hl : l+1 = 2*k)
    (glued : RowBound (l+2) R ∧ MatchAt (l+2) (negAt (2^(l+2))) R ∧
      viewRows (l+2) R = ball (2+(l+2)) (k : ℤ) ∧
      Gain (2+(l+2)) (k+1) (pack (l+2) (shape (negAt (2^(l+2))) R)))
    (actual_sort : RowBound (l+3) (parityRows R) →
      sortBits (2+(l+3)) (pack (l+3) (actual (l+3) (parityRows R))) =
      sortBits (2+(l+3)) (pack (l+3) (shape (negAt (2^(l+3))) (parityRows R))))
    (row_switch : RowBound (l+3) (parityRows R) →
      MatchAt (l+3) (negAt (2^(l+3))) (parityRows R) →
      BinarySeparation.sameData (2+(l+3)) (l+3)
        (pack (l+3) (actual (l+3) (parityRows R))) (pack (l+3) (parityRows R))) :
    Trial (k+2) := by
  obtain ⟨a,b,e,h⟩ := glued
  let X := pack (l+3) (actual (l+3) (parityRows R))
  let Y := pack (l+3) (parityRows R)
  have hn : (2+(l+2))+1 = (k+2)+(k+2) := by omega
  have hm : l+3 = (k+2)+(k+2)-2 := by omega
  have hd : 0 < k+2 := lt_of_lt_of_le (lt_of_lt_of_le (by decide : 0 < 2) hk)
    (Nat.le_add_right k 2)
  have sd : BinarySeparation.sameData ((2+(l+2))+1) (l+3) X Y :=
    row_switch (parity_bound a) (parity_match b)
  rw [hn,hm] at sd
  have act : sortBits ((2+(l+2))+1) X =
      sortBits ((2+(l+2))+1)
        (pack ((l+2)+1) (shape (negAt (2^((l+2)+1))) (parityRows R))) :=
    actual_sort (parity_bound a)
  rw [pack_shape_parity] at act
  have hx := parity_masks hn h
  rw [← profile_of_sortBits_eq act,hn] at hx
  have hy : profile ((2+(l+2))+1) Y = barrier (k+2) := by
    change profile ((2+(l+2))+1) (pack ((l+2)+1) (parityRows R)) = _
    rw [pack_parity]
    exact parity_barrier hn e
  rw [hn] at hy
  exact trial_from_masks hd sd hx hy

theorem fits_image (d : ℕ) (X : Words) :
    Fits d d X X ↔
    ∃ A B : Words, A ⊆ X ∧ B ⊆ X ∧ A.card = 2^d ∧ B.card = 2^d ∧
      (A ×ˢ B).image (fun z => (z.1+z.2) % 2^(d+d)) = range (2^(d+d)) := by
  constructor
  · rintro ⟨A,B,a,b,u,v,h⟩
    have size : A.card * B.card = 2^(d+d) := by rw [u,v,pow_add]
    exact ⟨A,B,a,b,u,v,((UniqueSums.iff_counts size).mpr h).covers size⟩
  · rintro ⟨A,B,a,b,u,v,h⟩
    have size : A.card * B.card = 2^(d+d) := by rw [u,v,pow_add]
    refine ⟨A,B,a,b,u,v,(UniqueSums.iff_counts size).mp ?_⟩
    unfold BinaryTiles.UniqueSums
    apply card_image_iff.mp
    rw [h,card_range,card_product,size]

theorem coarsen_trial (hd : 3 ≤ d) (sd : BinarySeparation.sameData (d+d) (d+d-2) X Y) :
    ∀ r ∈ range (4^d/16), cnt (4^d/16) X r = cnt (4^d/16) Y r := by
  have eq : 4^d = 2^(d+d-4)*16 := by
    rw [pow_four,show (16 : ℕ) = 2^4 by decide,← pow_add,show d+d-4+4 = d+d by omega]
  have dvd : 4^d/16 ∣ 2^(d+d-2) := by
    rw [eq,Nat.mul_div_cancel _ (by decide : 0 < 16)]
    exact pow_dvd_pow _ (by omega)
  exact coarsen_cnt (by positivity) dvd sd.2.2.2

/-- The image and coarsened histogram formulation of HT01. -/
theorem target_of_trials (h : ∀ d₀ : ℕ, ∃ d : ℕ, d₀ ≤ d ∧ 3 ≤ d ∧ Trial d) :
open scoped Classical in
∀ d₀ : ℕ, ∃ d : ℕ, d₀ ≤ d ∧ 3 ≤ d ∧
 let M := 4^d
 let m := 2^d
 let I := Finset.range M
 let T := 3*M/4 - Nat.choose (2*d) d / 2
 let cnt := fun (X : Finset ℕ) (r : ℕ) => (X.filter fun x => x % (M/16) = r).card
 let cor := fun (X : Finset ℕ) (h : ℕ) => (X.filter fun x => (x+h) % M ∈ X).card
 let tiles := fun X : Finset ℕ => ∃ A B : Finset ℕ, A ⊆ X ∧ B ⊆ X ∧
   A.card = m ∧ B.card = m ∧
   ((A ×ˢ B).image (fun p => (p.1+p.2) % M)) = I
 ∃ X Y : Finset ℕ, X ⊆ I ∧ Y ⊆ I ∧ X.card = T ∧ Y.card = T ∧
   (∀ r ∈ Finset.range (M/16), cnt X r = cnt Y r) ∧
   (∀ h ∈ I, cor X h = cor Y h) ∧ tiles X ∧ ¬ tiles Y := by
  intro d₀
  obtain ⟨d,h₀,hd,X,Y,sd,hX,hY,hg,hb⟩ := h d₀
  refine ⟨d,h₀,hd,X,Y,?_,?_,hX,hY,coarsen_trial hd sd,?_,?_,?_⟩
  · rw [pow_four]
    exact sd.1
  · rw [pow_four]
    exact sd.2.1
  · rw [pow_four]
    exact sd.2.2.1
  · rw [pow_four]
    exact (fits_image d X).mp hg
  · rw [pow_four]
    exact mt (fits_image d Y).mpr hb


end HT01

/-!
# Assembly from the three section witnesses

The fringe is obtained by appending low digits with one marked bit.
No assumption on the walk is needed for its rank.
-/
namespace HT01

open Finset BinaryTiles
open scoped Classical

theorem fringe_layer {p y : ℕ} (hy : y ∈ fringe p) :
    y < 2^(2+(2*p+3)) ∧ wt (2+(2*p+3)) y = p+1 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨hx,hw,_⟩ := mem_filter.mp hx
  have hx' := mem_range.mp hx
  have hwide : x < 2^(2+2*p) := by
    simpa only [mul_zero,zero_add] using (pack_lt hx').mpr (by decide : 0 < 2^2)
  have hwt : wt (2+2*p) x = p := by
    simpa only [mul_zero,zero_add,hw,show wt 2 0 = 0 by decide] using
      wt_pack hx' (by decide : 0 < 2^2)
  have h2 : 2 < 2^3 := by decide
  rw [← Nat.add_assoc,show (8 : ℕ) = 2^3 by decide]
  refine ⟨(pack_lt h2).mpr hwide,?_⟩
  rw [wt_pack h2 hwide,hwt,show wt 3 2 = 1 by decide]

/-- Combine the actual switch, the glued frame and the parity completion. -/
theorem trial_of_frame {l k : ℕ} {E U P V : Rows} {Z : Words} (hk : 2 ≤ k)
    (hl : l+1 = 2*k) (a : Frame l k E U P V Z) : Trial (k+2) :=
  trial_of_glued_rows (R := quad l E U P V) hk hl (frame_glue hk a) actual_sort row_switch

/-- The three independent existence statements suffice at a single scale. -/
theorem trial_of_sections {p : ℕ} (hp : 7 ≤ p)
    (EZ : ∃ E : Rows, RowBound (2*p+3) E ∧ MatchAt (2*p+3) (negAt (2^(2*p+3))) E ∧
      viewRows (2*p+3) E = ball (2+(2*p+3)) p ∪ fringe p)
    (Paired : ∃ U V : Rows, RowBound (2*p+3) U ∧ RowBound (2*p+3) V ∧
      (∀ x < 2^(2*p+3), tag4 (U x) = tag4 (V x)) ∧
      viewRows (2*p+3) U ∪ viewRows (2*p+3) V = ball (2+(2*p+3)) ((p : ℤ)+1) ∧
      viewRows (2*p+3) U ∩ viewRows (2*p+3) V = ball (2+(2*p+3)) ((p : ℤ)+1) \ fringe p)
    (Center : ∃ P : Rows, RowBound (2*p+3) P ∧ MatchAt (2*p+3) (revBits (2*p+3)) P ∧
      viewRows (2*p+3) P = ball (2+(2*p+3)) ((p : ℤ)+2) ∧
      Gain (2+(2*p+3)) (p+3) (pack (2*p+3) (shape (revBits (2*p+3)) P))) :
    Trial (p+4) := by
  obtain ⟨E,eb,em,eprof⟩ := EZ
  obtain ⟨U,V,ub,vb,uv,either,both⟩ := Paired
  obtain ⟨P,pb,pm,pprof,gain⟩ := Center
  have hk : 2 ≤ p+2 := le_trans (le_trans (by decide : 2 ≤ 7) hp) (Nat.le_add_right p 2)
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
  exact trial_of_frame hk (by omega) fe

/-- The odd parameters beginning at seven give unbounded dimensions. -/
theorem unbounded_of_odd_trials (h : ∀ p : ℕ, 7 ≤ p → Odd p → Trial (p+4)) :
    ∀ d₀ : ℕ, ∃ d : ℕ, d₀ ≤ d ∧ 3 ≤ d ∧ Trial d := by
  intro d₀
  exact ⟨2*d₀+7+4,by omega,by omega,h (2*d₀+7) (by omega) ⟨d₀+3,by omega⟩⟩


end HT01
