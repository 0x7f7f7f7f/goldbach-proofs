import Conjectures.PaperProblems.CycleEdgeBudget.PrefixSelection.Anchors

namespace CyclePartitionProof

/-!
# Incidence arithmetic for cycles and open paths

An interface to the path-partition theorem of Lovász in the form of
Bucić and Montgomery, Corollary 22. The interface
requires only a bound on endpoint occurrences. Parity and cost follow here.
-/

open Finset SimpleGraph

namespace PrefixSelection.Routing

variable {V I : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {x y : V} {Z : Finset V} {E D : Finset (Sym2 V)} {m : ℕ}
  {q : Query V m} {P : Paths G q}

lemma card_adjacent (E : Finset (Sym2 V)) (v : V) :
    (adjacentIn E v).card = (E.filter fun e => v ∈ e).card := by
  have eq : (adjacentIn E v).image (Sym2.mk v) = E.filter fun e => v ∈ e := by
    ext e
    constructor
    · intro h
      obtain ⟨w,hw,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_adjacentIn.mp hw,by simp⟩
    · intro h
      obtain ⟨he,hv⟩ := mem_filter.mp h
      induction e using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hv with rfl|rfl
        · exact mem_image.mpr ⟨_,mem_adjacentIn.mpr he,rfl⟩
        · exact mem_image.mpr ⟨_,mem_adjacentIn.mpr (Sym2.eq_swap ▸ he),Sym2.eq_swap⟩
  rw [← eq,card_image_of_injective _ (fun _ _ h => Sym2.congr_right.mp h)]

lemma adjacent_walk {p : G.Walk x y} (hp : p.IsTrail) (v : V) :
    Even (adjacentIn (used p) v).card ↔ x ≠ y → v ≠ x ∧ v ≠ y := by
  have eq : used p = hp.edgesFinset := by ext; simp [Walk.IsTrail.edgesFinset]
  rw [card_adjacent,eq, ← hp.even_countP_edges_iff,
    ← Multiset.coe_countP, Multiset.countP_eq_card_filter]
  simp [Finset.card_def]

lemma adjacent_sum (E : I → Finset (Sym2 V)) (S : Finset I)
    (hd : Pairwise fun i j => Disjoint (E i) (E j)) (v : V) :
    (adjacentIn (S.biUnion E) v).card = ∑ i ∈ S, (adjacentIn (E i) v).card := by
  have eq : adjacentIn (S.biUnion E) v = S.biUnion fun i => adjacentIn (E i) v := by
    ext
    simp
  rw [eq]
  apply card_biUnion
  intro i _ j _ hij
  exact Finset.disjoint_left.mpr fun _ hi hj => Finset.disjoint_left.mp
    (hd hij) (mem_adjacentIn.mp hi) (mem_adjacentIn.mp hj)

lemma Cover.even (h : Cover G E m) (v : V) : Even (adjacentIn E v).card := by
  obtain ⟨C,hC,hd,rfl⟩ := h
  rw [adjacent_sum C _ hd]
  refine Finset.sum_induction _ Even (fun _ _ => Even.add) ⟨0,rfl⟩ ?_
  intro i _
  obtain ⟨x,p,hp,he⟩ := hC i
  rw [he,adjacent_walk hp.isTrail]
  exact fun h => (h rfl).elim

lemma Cover.subset (h : Cover G E m) [DecidableRel G.Adj] : E ⊆ G.edgeFinset := by
  obtain ⟨C,hC,_,rfl⟩ := h
  intro e he
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
  obtain ⟨x,p,_,he⟩ := hC i
  rw [he] at hi
  exact G.mem_edgeFinset.mpr (p.edges_subset_edgeSet (mem_used.mp hi))

lemma card_sub (h : D ⊆ E) (v : V) :
    (adjacentIn (E \ D) v).card + (adjacentIn D v).card = (adjacentIn E v).card := by
  have eq : adjacentIn (E \ D) v = adjacentIn E v \ adjacentIn D v := by ext; simp
  rw [eq]
  exact card_sdiff_add_card_eq_card
    (show adjacentIn D v ⊆ adjacentIn E v from fun _ hw =>
      mem_adjacentIn.mpr (h (mem_adjacentIn.mp hw)))

namespace OpenFamily

theorem parity (h : OpenFamily G Z E q P) (v : V) :
    Even ((adjacentIn E v).card + hits q univ v) := by
  rw [h.covers,edges,adjacent_sum _ _ h.apart,hits,card_filter,← Finset.sum_add_distrib]
  refine Finset.sum_induction _ Even (fun _ _ => Even.add) ⟨0,rfl⟩ ?_
  intro i _
  have hi := adjacent_walk (h.simple i).isTrail v
  have hn := (q i).ne
  split
  · rename_i hv
    have hnot : ¬ Even (adjacentIn (used (P i)) v).card := by
      intro h
      exact hv.elim (hi.mp h hn).1 (hi.mp h hn).2
    rw [Nat.even_iff] at hnot ⊢
    omega
  · rename_i hv
    rw [Nat.add_zero,hi]
    exact fun _ => not_or.mp hv

theorem odd (h : OpenFamily G Z E q P) (v : V)
    (ho : ¬ Even (adjacentIn E v).card) (hb : hits q univ v ≤ 2) :
    hits q univ v = 1 := by
  have hp := h.parity v
  rw [Nat.even_iff] at ho hp
  omega

omit [Fintype V] in
theorem avoid (h : OpenFamily G Z E q P) {B : Finset V}
    (hc : ∀ e ∈ E, ¬ Touches B e) : OpenFamily G B E q P := by
  refine ⟨h.labels,h.allow,?_,h.simple,h.apart,h.covers⟩
  intro i v hv hvB
  obtain ⟨e,he,hve⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil
    (Walk.not_nil_of_ne (q i).ne)).mp hv
  apply hc e _ ⟨v,hvB,hve⟩
  rw [h.covers]
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_used.mpr he⟩

omit [Fintype V] in
theorem zero (h : OpenFamily G Z E q P) {v : V} (hv : v ∈ Z) :
    hits q univ v = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  rcases (mem_filter.mp hi).2 with rfl|rfl
  · exact (clear_ends (h.outside i)).1 hv
  · exact (clear_ends (h.outside i)).2 hv

theorem total (q : Query V m) : ∑ v, hits q univ v = 2*m := by
  simp only [hits,card_filter]
  rw [Finset.sum_comm]
  have one (i : Fin m) :
      (∑ v, if v = (q i).src ∨ v = (q i).dst then 1 else 0) = 2 := by
    rw [← card_filter]
    have eq : univ.filter (fun v => v = (q i).src ∨ v = (q i).dst) =
        {(q i).src,(q i).dst} := by ext; simp
    rw [eq,card_pair (q i).ne]
  simp [one,mul_comm]

theorem cost (h : OpenFamily G Z E q P) (X : Finset V)
    (ho : ∀ x ∈ X, ¬ Even (adjacentIn E x).card) (hb : ∀ v, hits q univ v ≤ 2) :
    2*m + 2*Z.card + X.card ≤ 2*Fintype.card V := by
  have one (v : V) : hits q univ v + 2*(if v ∈ Z then 1 else 0) +
      (if v ∈ X then 1 else 0) ≤ 2 := by
    have ht : v ∈ X → hits q univ v = 1 := fun hv => h.odd v (ho v hv) (hb v)
    have hz : v ∈ Z → hits q univ v = 0 := fun hv => h.zero hv
    have := hb v
    split_ifs <;> grind
  have hh := Finset.sum_le_sum (s := univ) (fun v _ => one v)
  have eq (S : Finset V) : (∑ v, if v ∈ S then 1 else 0) = S.card := by
    rw [← card_filter]
    simp
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,total,← Finset.mul_sum,eq,eq] at hh
  simpa [mul_comm] using hh

end OpenFamily

/-- Positive paths with distinct endpoints, using each vertex at most
twice as an endpoint. No quota on internal vertices is required. -/
def PathRule (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ E ⊆ G.edgeFinset, ∃ (m : ℕ) (q : Query V m) (P : Paths G q),
    OpenFamily G ∅ E q P ∧ ∀ v, hits q univ v ≤ 2

end PrefixSelection.Routing

end CyclePartitionProof
