import Conjectures.PaperProblems.CycleEdgeBudget.PrefixSelection.Parity

namespace CyclePartitionProof

/-!
# Choosing spare edges and the two parity adjustments

The large set X is outside three disjoint samples A, B, F. Reserving
one edge to B per vertex of X is what permits the second closure.
-/

open Finset SimpleGraph

namespace PrefixSelection.Routing

variable {V : Type*} [DecidableEq V] {X Y A B F : Finset V}
  {x y : V} {f g t : V → V} {e : Sym2 V}

def spokes (X : Finset V) (f : V → V) : Finset (Sym2 V) :=
  X.image fun x => s(x,f x)

lemma mem_spokes (hx : x ∈ X) : s(x,f x) ∈ spokes X f := mem_image_of_mem _ hx

lemma spoke_touch (he : e ∈ spokes X f) : Touches X e := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  exact ⟨x,hx,by simp⟩

omit [DecidableEq V] in
lemma touch_pair : Touches X s(x,y) ↔ x ∈ X ∨ y ∈ X := by
  simp [Touches,Sym2.mem_iff, and_or_left, exists_or]

omit [DecidableEq V] in
lemma internal_avoids (hd : Disjoint X B) (he : Internal B e) :
    ¬ Touches X e := by
  rintro ⟨x,hx,hxe⟩
  exact Finset.disjoint_left.mp hd hx (he _ hxe)

lemma spoke_iff (hx : x ∈ X) (ho : ∀ z ∈ Y, f z ∉ X) :
    s(x,y) ∈ spokes Y f ↔ x ∈ Y ∧ y = f x := by
  constructor
  · intro h
    obtain ⟨z,hz,he⟩ := mem_image.mp h
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨_,he⟩
    · exact ⟨hz,rfl⟩
    · exact (ho _ hz (he.symm ▸ hx)).elim
  · rintro ⟨h,rfl⟩
    exact mem_spokes h

variable [Fintype V] {D E S : Finset (Sym2 V)}

lemma spoke_row (hx : x ∈ X) (ho : ∀ z ∈ Y, f z ∉ X) :
    (adjacentIn (spokes Y f) x).card = if x ∈ Y then 1 else 0 := by
  by_cases h : x ∈ Y
  · have he : adjacentIn (spokes Y f) x = {f x} := by
      ext; simp [spoke_iff hx ho,h]
    simp [he,h]
  · have he : adjacentIn (spokes Y f) x = ∅ := by
      ext; simp [spoke_iff hx ho,h]
    simp [he,h]

lemma even_after_delete (ho : ∀ z ∈ X, g z ∉ X)
    (he : S = spokes (X.filter fun z => ¬ Even (adjacentIn E z).card) g)
    (hsub : S ⊆ E) (hx : x ∈ X) : Even (adjacentIn (E \ S) x).card := by
  have hs := card_sub hsub x
  have row : (adjacentIn S x).card = if ¬ Even (adjacentIn E x).card then 1 else 0 := by
    rw [he,spoke_row hx (fun z hz => ho z (mem_filter.mp hz).1)]
    simp only [mem_filter,hx,true_and]
  rw [row] at hs
  simp only [Nat.even_iff] at hs
  rw [Nat.even_iff]
  split at hs <;> omega

lemma odd_after_add (ho : ∀ z ∈ X, t z ∉ X)
    (he : D = spokes (X.filter fun z => Even (adjacentIn E z).card) t)
    (hd : Disjoint E D) (hx : x ∈ X) : ¬ Even (adjacentIn (E ∪ D) x).card := by
  have hs := card_sub (show D ⊆ E ∪ D from subset_union_right) x
  rw [union_sdiff_cancel_right hd] at hs
  have row : (adjacentIn D x).card = if Even (adjacentIn E x).card then 1 else 0 := by
    rw [he,spoke_row hx (fun z hz => ho z (mem_filter.mp hz).1)]
    simp only [mem_filter,hx,true_and]
  rw [row] at hs
  simp only [Nat.even_iff] at hs
  rw [Nat.even_iff]
  split at hs <;> omega

variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

structure Setup (G : SimpleGraph V) (X A B F : Finset V) (f g : V → V) (k : ℕ) : Prop where
  xa : Disjoint X A
  xb : Disjoint X B
  xf : Disjoint X F
  ab : Disjoint A B
  af : Disjoint A F
  bf : Disjoint B F
  marks : Marks G B k f g
  adjust : ∀ x, ∃ y ∈ F, G.Adj x y

structure Start (G : SimpleGraph V) [DecidableRel G.Adj] (X A B : Finset V) (f g : V → V)
    (S E : Finset (Sym2 V)) : Prop where
  small : S.card ≤ X.card
  subset : S ⊆ G.edgeFinset
  marked : S ⊆ Routing.marked B f g
  touch : ∀ e ∈ S, Touches X e
  even : ∀ x ∈ X, Even (adjacentIn (G.edgeFinset \ S) x).card
  first : E ⊆ G.edgeFinset \ S
  active : ∀ e ∈ E, Touches X e
  clear : ∀ e ∈ E, ¬ Touches A e
  odd : ∀ x ∈ X, ¬ Even (adjacentIn E x).card
  reserve : spokes X f ⊆ (G.edgeFinset \ S) \ E
  excludes : ∀ e ∈ (G.edgeFinset \ S) \ E, Touches X e → Touches B e → e ∈ spokes X f

namespace Setup

omit [DecidableRel G.Adj] in
lemma choose (J : Setup G X A B F f g k) (hx : x ∈ X) :
    (f x ∈ B ∧ G.Adj x (f x)) ∧ (g x ∈ B ∧ G.Adj x (g x)) ∧ f x ≠ g x :=
  J.marks.choices _ (Finset.disjoint_left.mp J.xb hx)

omit [DecidableRel G.Adj] in
lemma reserve_marked (J : Setup G X A B F f g k) : spokes X f ⊆ marked B f g := by
  intro e he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  exact mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨mem_univ _,Finset.disjoint_left.mp J.xb hx⟩,
    by simp⟩

lemma no_reserve_spare (J : Setup G X A B F f g k) {Y : Finset V} (hy : Y ⊆ X) :
    spokes X f ⊆ G.edgeFinset \ spokes Y g := by
  intro e he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  refine mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr (J.choose hx).1.2,?_⟩
  have ho (z) (hz : z ∈ Y) := Finset.disjoint_right.mp J.xb (J.choose (hy hz)).2.1.1
  exact fun h => (J.choose hx).2.2 ((spoke_iff hx ho).mp h).2

omit [DecidableRel G.Adj] in
lemma outside (J : Setup G X A B F f g k) (hx : Touches X e) (hb : Touches B e) :
    ¬ Touches A e ∧ ¬ Touches F e := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [touch_pair] at *
    have hxa := Finset.disjoint_left.mp J.xa
    have hxb := Finset.disjoint_left.mp J.xb
    have hxf := Finset.disjoint_left.mp J.xf
    have hab := Finset.disjoint_left.mp J.ab
    have hbf := Finset.disjoint_left.mp J.bf
    grind

set_option maxHeartbeats 450000 in
theorem start (J : Setup G X A B F f g k) :
    ∃ S E, Start G X A B f g S E := by
  classical
  let Y := X.filter fun z => ¬ Even (adjacentIn G.edgeFinset z).card
  have hy : Y ⊆ X := filter_subset _ _
  let S := spokes Y g
  let K := G.edgeFinset \ S
  have hs : S ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact G.mem_edgeFinset.mpr (J.choose (hy hx)).2.1.2
  have reserve : spokes X f ⊆ K := J.no_reserve_spare hy
  let C := K.filter fun e =>
    Touches X e ∧ ¬ Touches A e ∧ ¬ Touches F e ∧ e ∉ spokes X f
  choose t ht using J.adjust
  let W := X.filter fun z => Even (adjacentIn C z).card
  have hw : W ⊆ X := filter_subset _ _
  let D := spokes W t
  have dx : ∀ e ∈ D, Touches X e := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact ⟨x,hw hx,by simp⟩
  have df : ∀ e ∈ D, Touches F e := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact ⟨_,(ht x).1,by simp⟩
  have db : ∀ e ∈ D, ¬ Touches B e := by
    intro e he hb
    exact (J.outside (dx _ he) hb).2 (df _ he)
  have cd : Disjoint C D := Finset.disjoint_left.mpr fun e hc hd =>
    (mem_filter.mp hc).2.2.2.1 (df e hd)
  refine ⟨S,C ∪ D,card_image_le.trans (card_le_card hy),hs,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨mem_univ _,Finset.disjoint_left.mp J.xb
      (hy hx)⟩, by simp⟩
  · intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact ⟨x,hy hx,by simp⟩
  · intro x hx
    exact even_after_delete (fun _ hz => Finset.disjoint_right.mp J.xb (J.choose hz).2.1.1)
      rfl hs hx
  · intro e he
    rcases mem_union.mp he with hc|hd
    · exact (mem_filter.mp hc).1
    · refine mem_sdiff.mpr ⟨?_,?_⟩
      · obtain ⟨x,_,rfl⟩ := mem_image.mp hd
        exact G.mem_edgeFinset.mpr (ht x).2
      · intro heS
        apply db e hd
        obtain ⟨x,hx,rfl⟩ := mem_image.mp heS
        exact ⟨_,(J.choose (hy hx)).2.1.1,by simp⟩
  · intro e he
    rcases mem_union.mp he with hc|hd
    · exact (mem_filter.mp hc).2.1
    · exact dx e hd
  · intro e he
    rcases mem_union.mp he with hc|hd
    · exact (mem_filter.mp hc).2.2.1
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      exact fun h => (touch_pair.mp h).elim
        (Finset.disjoint_left.mp J.xa (hw hx)) (Finset.disjoint_right.mp J.af (ht x).1)
  · intro x hx
    exact odd_after_add (fun z _ => Finset.disjoint_right.mp J.xf (ht z).1) rfl cd hx
  · intro e he
    refine mem_sdiff.mpr ⟨reserve he,?_⟩
    intro hm
    rcases mem_union.mp hm with hc|hd
    · exact (mem_filter.mp hc).2.2.2.2 he
    · apply db e hd
      obtain ⟨x,hx,rfl⟩ := mem_image.mp he
      exact ⟨_,(J.choose hx).1.1,by simp⟩
  · intro e he hx hb
    by_contra h
    obtain ⟨ha,hf⟩ := J.outside hx hb
    exact (mem_sdiff.mp he).2 (mem_union_left _ (mem_filter.mpr
      ⟨(mem_sdiff.mp he).1,hx,ha,hf,h⟩))

end Setup
end PrefixSelection.Routing

end CyclePartitionProof
