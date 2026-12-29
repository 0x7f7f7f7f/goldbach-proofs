import Conjectures.ArxivProblems.ScaledRainbowCover.Outside

open Finset
open scoped Classical
namespace PartitionCuts.Cover.Scaled.Plan

variable {I V : Type} [LinearOrder V] [Fintype V] {F : I → Finset (Finset V)}
  {d : ℕ} {r i j : I} {C : Finset V} {p : Plan F d C i} {q : Plan F d C j}
  {t : p.x.Cut} {u : q.x.Cut} {w : V → Bool}

private lemma upper (hd : 224 ≤ d) (hn : ¬ Gain F d) (hc : ∃ B ∈ F r, C ⊆ B)
    (hi : i ≠ r) (hj : j ≠ r) (hne : i ≠ j) (ht : w ∈ p.shade t) (hu : w ∈ q.shade u)
    (he : p.tag t = q.tag u) :
    (p.A t).card + (q.B u).card + C.card ≤
      d + (p.x.red t).cost + (q.x.blue u).cost := by
  obtain ⟨h₁,h₂⟩ := p.quota_ok hd t q u he
  have h := splice_three (p.x.red t) (q.x.blue u) hne hi hj hc h₁ h₂ hn
  have dis := disjoint_union_left.mpr ⟨p.red_out t,q.blue_out u⟩
  rw [← card_union_of_disjoint (p.cross ht hu), ← card_union_of_disjoint dis]
  exact (card_le_card (union_subset_union
    (union_subset_union (p.red_sub t) (q.blue_sub u)) Subset.rfl)).trans h

/- For compatible cuts on different rows all four inequalities are equalities.
   In particular both rows contain the entire reserve, and their red gains
   outside the reserve agree. -/
lemma splice (hd : 224 ≤ d) (hn : ¬ Gain F d) (hc : ∃ B ∈ F r, C ⊆ B)
    (hi : i ≠ r) (hj : j ≠ r) (hne : i ≠ j) (ht : w ∈ p.shade t) (hu : w ∈ q.shade u)
    (he : p.tag t = q.tag u) :
    (p.A t).card + (q.x.red u).cost = (q.A u).card + (p.x.red t).cost ∧
      ¬ p.inside t ⊆ q.inside u := by
  have h₁ := upper hd hn hc hi hj hne ht hu he
  have h₂ := upper hd hn hc hj hi hne.symm hu ht he.symm
  have h₃ := p.lower t
  have h₄ := q.lower u
  refine ⟨by omega,?_⟩
  intro hsub
  have hfull := p.full t (by omega)
  have hC : C ⊆ (q.x.red u).points ∪ (p.x.blue t).points := by
    intro v hv
    have h := hfull hv
    rw [← (p.x.split_points t).1] at h
    rcases mem_union.mp h with ha|hb
    · exact mem_union_left _ (mem_inter.mp (hsub (mem_inter.mpr ⟨ha,hv⟩))).1
    · exact mem_union_right _ hb
  obtain ⟨hq,hp⟩ := q.quota_ok hd u p t he.symm
  refine hn (two_anchors (q.x.red u) (p.x.blue t) hne.symm (by omega) (by omega) ?_)
  have hcard := card_le_card
    (union_subset (union_subset_union (q.red_sub u) (p.blue_sub t)) hC)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨q.red_out u,p.blue_out t⟩),
    card_union_of_disjoint (q.cross hu ht)] at hcard
  omega

variable {s : p.x.Cut}

lemma outside_fixed (ht : w ∈ p.shade t) (hs : w ∈ p.shade s) : p.A t = p.A s := by
  have aux {a b : p.x.Cut} (ha : w ∈ p.shade a) (hb : w ∈ p.shade b) : p.A a ⊆ p.A b := by
    intro v hv
    have h : v ∈ p.out := (p.split a).1 ▸ mem_union_left (p.B a) hv
    rw [← (p.split b).1] at h
    exact (mem_union.mp h).resolve_right (disjoint_left.mp (p.cross ha hb) hv)
  exact Subset.antisymm (aux ht hs) (aux hs ht)

/- On a fixed row, any packet which moves from red to blue must live
   entirely in the reserve. -/
lemma moved (ht : w ∈ p.shade t) (hs : w ∈ p.shade s)
    {E : Finset V} (he : E ∈ t.val) (ho : E ∉ s.val) :
    E ⊆ C ∧ E ⊆ p.inside t ∧ Disjoint E (p.inside s) := by
  have hE := mem_powerset.mp t.property he
  have hR : E ⊆ (p.x.red t).points := fun _ hv => mem_union_right _
    (mem_biUnion.mpr ⟨E,he,hv⟩)
  have hB : E ⊆ (p.x.blue s).points := fun _ hv => mem_union_right _
    (mem_biUnion.mpr ⟨E,mem_sdiff.mpr ⟨hE,ho⟩,hv⟩)
  have hn : E ⊆ C := by
    intro v hv
    by_contra hh
    have hD : v ∉ p.D := by
      intro h
      have h₁ : v ∈ (p.x.red s).points := mem_union_left _ (mem_sdiff.mp (p.sub h)).1
      exact disjoint_left.mp (p.x.split_points s).2 h₁ (hB hv)
    exact disjoint_left.mp (p.cross ht hs) (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hR hv,hh⟩,hD⟩)
      (mem_sdiff.mpr ⟨hB hv,hh⟩)
  exact ⟨hn,subset_inter hR hn,(p.x.split_points s).2.symm.mono hB inter_subset_left⟩

lemma same_order (ht : w ∈ p.shade t) (hs : w ∈ p.shade s)
    (hcost : (p.x.red t).cost = (p.x.red s).cost)
    (hsub : p.inside t ⊆ p.inside s) : t = s := by
  apply Subtype.ext
  apply eq_of_subset_of_card_le _ (show s.val.card ≤ t.val.card by
    change t.val.card + 1 = s.val.card + 1 at hcost
    omega)
  intro E he
  by_contra ho
  have hh := moved ht hs he ho
  have hE := p.x.row.sizes E (p.x.mem_extra.mp (mem_powerset.mp t.property he)).2.2
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < E.card by omega)
  exact disjoint_left.mp hh.2.2 hv (hsub (hh.2.1 hv))

def free (p : Plan F d C i) := p.x.extra.filter fun E => E ⊆ C

lemma free_count (p : Plan F d C i) : p.free.card ≤ C.card/2 := by
  have hs : p.free ⊆ F i := fun _ h => (p.x.mem_extra.mp (mem_filter.mp h).1).2.2
  have hd : (p.free : Set (Finset V)).PairwiseDisjoint id :=
    fun _ ha _ hb hne => p.x.row.apart (hs ha) (hs hb) hne
  have hh : p.free.biUnion id ⊆ C := by
    intro v hv
    obtain ⟨E,he,hv⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp he).2 hv
  have h := card_le_card hh
  rw [card_biUnion hd] at h
  have hm := card_nsmul_le_sum p.free card 2 fun E he => p.x.row.sizes E (hs he)
  rw [smul_eq_mul] at hm
  change p.free.card*2 ≤ ∑ E ∈ p.free, E.card at hm
  change (∑ E ∈ p.free, E.card) ≤ C.card at h
  omega

lemma free_inj (ht : w ∈ p.shade t) (hs : w ∈ p.shade s)
    (h : t.val ∩ p.free = s.val ∩ p.free) : t = s := by
  have aux {t s : p.x.Cut} (ht : w ∈ p.shade t) (hs : w ∈ p.shade s)
      (h : t.val ∩ p.free = s.val ∩ p.free) : t.val ⊆ s.val := by
    intro E he
    by_contra ho
    have hf : E ∈ p.free :=
      mem_filter.mpr ⟨mem_powerset.mp t.property he,(moved ht hs he ho).1⟩
    have hx : E ∈ t.val ∩ p.free := mem_inter.mpr ⟨he,hf⟩
    rw [h] at hx
    exact ho (mem_inter.mp hx).1
  exact Subtype.ext (Subset.antisymm (aux ht hs h) (aux hs ht h.symm))

end PartitionCuts.Cover.Scaled.Plan
