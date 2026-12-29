import Conjectures.ArxivProblems.ScaledRainbowCover.Short

/- Reserve one more column. Besides the usual splice using two anchors we can
   append its packet C, because we group costs in intervals one unit shorter
   than the slack available in each quota. -/
open Finset
open scoped Classical
namespace PartitionCuts.Cover.Scaled

variable {I V : Type} [LinearOrder V] {F : I → Finset (Finset V)}
    {d q q' : ℕ} {r i j : I} {C : Finset V}

lemma splice_three (x : Side F d q i) (y : Side F d q' j)
    (hne : i ≠ j) (hi : i ≠ r) (hj : j ≠ r) (hc : ∃ B ∈ F r, C ⊆ B)
    (hx : x.cost+y.cost+1 ≤ q) (hy : x.cost+y.cost+1 ≤ q')
    (hn : ¬ Gain F d) :
    (x.points ∪ y.points ∪ C).card ≤ d+x.cost+y.cost := by
  by_contra! h
  obtain ⟨B,hB,hCB⟩ := hc
  let L : Finset I := {i,j,r}
  let p (k : I) := if k = i then x.main else if k = j then y.main else B
  have hl : L.card = 3 := by simp [L,hne,hi,hj]
  have hp : L.biUnion p = x.main ∪ (y.main ∪ B) := by
    simp only [L,biUnion_insert,singleton_biUnion]
    simp [p,hne.symm,hi.symm,hj.symm]
  have hs : L.card+(x.rest ∪ y.rest).card ≤ x.cost+y.cost+1 := by
    unfold Side.cost
    have := card_union_le x.rest y.rest
    omega
  refine hn (supply_gain (x.rest ∪ y.rest) L p ?_ ?_ ?_)
  · intro k hk
    simp only [L,mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl
    · simpa [p] using x.own
    · simpa [p,hne.symm] using y.own
    · simpa [p,hi.symm,hj.symm] using hB
  · intro A ha
    rcases mem_union.mp ha with ha|ha
    · exact ⟨x.short _ ha,q,hs.trans hx,x.flex _ ha⟩
    · exact ⟨y.short _ ha,q',hs.trans hy,y.flex _ ha⟩
  · have he : L.biUnion p ∪ (x.rest ∪ y.rest).biUnion id = x.points ∪ y.points ∪ B := by
      rw [hp,union_biUnion]
      unfold Side.points
      ac_rfl
    rw [he]
    exact le_trans (by omega : d+_ ≤ (x.points ∪ y.points ∪ C).card)
      (card_le_card (union_subset_union Subset.rfl hCB))

/- If e points of C are absent from the row, leave e−1 points of the first
   anchor uncolored as well. This normalizes the size of every outside event
   to within a factor of two, while keeping a strict surplus whenever e>0. -/
structure Plan (F : I → Finset (Finset V)) (d : ℕ) (C : Finset V) (i : I) where
  x : Pair F d i
  D : Finset V
  sub : D ⊆ x.first \ C
  num : D.card = (C \ (F i).biUnion id).card - 1

lemma plan_exists (ht : Row (F i) d) (hd : 0 < d) (hn : ¬ Gain F d)
    (hs : ¬ Short F d i) (hc : C.card = d/16+1) : Nonempty (Plan F d C i) := by
  obtain ⟨x⟩ := long_pair ht hd hn hs
  have h₁ : x.first ⊆ (F i).biUnion id := fun _ h => mem_biUnion.mpr ⟨_,x.left,h⟩
  have h₂ : C \ (F i).biUnion id ⊆ C \ x.first := sdiff_subset_sdiff Subset.rfl h₁
  have h₃ := (card_sdiff_le_card_sdiff_iff (s:=C) (t:=x.first)).mpr
    (hc.le.trans (long_first x hn hs))
  obtain ⟨D,hD,he⟩ := exists_subset_card_eq
    ((Nat.sub_le _ 1).trans ((card_le_card h₂).trans h₃))
  exact ⟨⟨x,D,hD,he⟩⟩

namespace Plan

variable (p : Plan F d C i)

def out := ((F i).biUnion id \ C) \ p.D
def A (t : p.x.Cut) := ((p.x.red t).points \ C) \ p.D
def B (t : p.x.Cut) := (p.x.blue t).points \ C
def inside (t : p.x.Cut) := (p.x.red t).points ∩ C

lemma red_sub (t : p.x.Cut) : p.A t ⊆ (p.x.red t).points :=
  sdiff_subset.trans sdiff_subset

lemma blue_sub (t : p.x.Cut) : p.B t ⊆ (p.x.blue t).points := sdiff_subset

lemma red_out (t : p.x.Cut) : Disjoint (p.A t) C :=
  sdiff_disjoint.mono_left sdiff_subset

lemma blue_out (t : p.x.Cut) : Disjoint (p.B t) C := sdiff_disjoint

lemma split (t : p.x.Cut) : p.A t ∪ p.B t = p.out ∧ Disjoint (p.A t) (p.B t) := by
  obtain ⟨he,hd⟩ := p.x.split_points t
  refine ⟨?_,hd.mono (p.red_sub t) (p.blue_sub t)⟩
  have hD : p.D ⊆ (p.x.red t).points := fun _ h => mem_union_left _ (mem_sdiff.mp (p.sub h)).1
  have hnone := hd.mono_left hD
  unfold A B out
  rw [← he]
  ext v
  have hh : v ∈ p.D → v ∉ (p.x.blue t).points := fun h => disjoint_left.mp hnone h
  simp only [mem_union,mem_sdiff]
  tauto

lemma out_size :
    p.out.card + C.card =
      d + (F i).card + ((C \ (F i).biUnion id).card - p.D.card) := by
  have hs : p.D ⊆ (F i).biUnion id \ C := by
    intro v hv
    obtain ⟨hx,hc⟩ := mem_sdiff.mp (p.sub hv)
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨_,p.x.left,hx⟩,hc⟩
  have h := card_sdiff_add_card_eq_card hs
  have h₁ := card_sdiff_add_card ((F i).biUnion id) C
  have h₂ := card_sdiff_add_card C ((F i).biUnion id)
  rw [union_comm] at h₂
  have := p.x.row.total
  have hD := p.num
  unfold out
  omega

lemma lower (t : p.x.Cut) :
    d + (p.x.red t).cost + (p.x.blue t).cost ≤ (p.A t).card + (p.B t).card + C.card := by
  rw [← card_union_of_disjoint (p.split t).2,(p.split t).1,p.out_size]
  have := p.x.price t
  omega

lemma full (t : p.x.Cut)
    (h : (p.A t).card + (p.B t).card + C.card ≤
      d + (p.x.red t).cost + (p.x.blue t).cost) : C ⊆ (F i).biUnion id := by
  rw [← card_union_of_disjoint (p.split t).2,(p.split t).1,p.out_size] at h
  have := p.x.price t
  have hD := p.num
  exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))

def tag (t : p.x.Cut) : ℕ × ℕ :=
  ((p.x.red t).cost / (d/12), (p.x.blue t).cost / (d/12))

lemma tag_range (hd : 224 ≤ d) (t : p.x.Cut) : p.tag t ∈ (range 13) ×ˢ (range 13) := by
  have hp := p.x.price t
  have hl := p.x.row.length
  have h : 0 < d/12 := by omega
  simp only [tag,mem_product,mem_range,Nat.div_lt_iff_lt_mul h]
  omega

lemma quota_ok (hd : 224 ≤ d) (t : p.x.Cut) (q : Plan F d C j) (u : q.x.Cut)
    (he : p.tag t = q.tag u) :
    (p.x.red t).cost + (q.x.blue u).cost + 1 ≤ quota F d i ∧
      (p.x.red t).cost + (q.x.blue u).cost + 1 ≤ quota F d j := by
  have aux (a b : ℕ) (h : a/(d/12) = b/(d/12)) : a < b+d/12 := by
    have h₁ := Nat.mod_add_div a (d/12)
    have h₂ := Nat.mod_add_div b (d/12)
    have h₃ := Nat.mod_lt a (by omega : 0 < d/12)
    rw [h] at h₁
    omega
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have hr := aux (p.x.red t).cost (q.x.red u).cost h₁
  have hb := aux (q.x.blue u).cost (p.x.blue t).cost h₂.symm
  have hp := p.x.price t
  have hq := q.x.price u
  have qi : quota F d i = (F i).card+d/12 := rfl
  have qj : quota F d j = (F j).card+d/12 := rfl
  omega

variable [Fintype V]

def shade (t : p.x.Cut) := face p.out (fun v => decide (v ∈ p.A t))

lemma cross {t : p.x.Cut} {q : Plan F d C j} {u : q.x.Cut} {w : V → Bool}
    (ht : w ∈ p.shade t) (hu : w ∈ q.shade u) : Disjoint (p.A t) (q.B u) := by
  apply disjoint_left.mpr
  intro v hv hw
  have hp : v ∈ p.out := (p.split t).1 ▸ mem_union_left (p.B t) hv
  have hq : v ∈ q.out := (q.split u).1 ▸ mem_union_right (q.A u) hw
  have htv := (mem_face _ _ _).mp ht v hp
  have huv := (mem_face _ _ _).mp hu v hq
  simp only [decide_eq_true hv] at htv
  simp only [decide_eq_false (disjoint_right.mp (q.split u).2 hw)] at huv
  exact (show true ≠ false by decide) (htv.symm.trans huv)

end Plan
end PartitionCuts.Cover.Scaled
