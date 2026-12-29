import Conjectures.PaperProblems.CycleEdgeBudget.PrefixSelection.Bundle

namespace CyclePartitionProof

/-!
# Lifting an edge-disjoint family of cycles

The assigned routes are grouped by cycle and disjoint across all requests
as edge sets. A merged vertex that needs no route becomes a trivial path.
-/

open Finset SimpleGraph

namespace PrefixSelection.Lift.Ring

open PrefixSelection.Routing

variable {W V : Type*} [DecidableEq V] [DecidableEq W] {H : SimpleGraph W}
    {G : SimpleGraph V} {π : V → W} {R : Finset (Sym2 V)} {m : ℕ}
    {J : Family H π R m} {Q : Paths G (job J)}

structure Routed (J : Family H π R m) (Q : Paths G (job J)) : Prop where
  simple : ∀ a, (Q a).IsPath
  fresh : ∀ a, Disjoint (used (Q a)) R
  avoid : ∀ a, Disjoint (inside (Q a)) (J a.val.1).ports.ends
  apart : Pairwise fun a b => Disjoint (used (Q a)) (used (Q b))
  team : ∀ a b, a ≠ b → a.val.1 = b.val.1 → Disjoint (inside (Q a)) (inside (Q b))

def fill (Q : Paths G (job J)) (i : Fin m) : (J i).ports.Connect G :=
  fun j => if h : different J (i,j) then Q ⟨(i,j),h⟩
    else Walk.nil.copy rfl (not_ne_iff.mp h)

lemma fill_true (Q : Paths G (job J)) {i : Fin m} {j : W} (h : different J (i,j)) :
    fill Q i j = Q ⟨(i,j),h⟩ := dite_eq_left h

lemma fill_false (Q : Paths G (job J)) {i : Fin m} {j : W} (h : ¬ different J (i,j)) :
    fill Q i j = Walk.nil.copy rfl (not_ne_iff.mp h) := dite_eq_right h

def insideEdges (Q : Paths G (job J)) (i : Fin m) :=
  (J i).walk.support.toFinset.biUnion fun j => used (fill Q i j)

def outerEdges (J : Family H π R m) (i : Fin m) :=
  R.filter fun e => Sym2.map π e ∈ used (J i).walk

theorem inside_iff {i : Fin m} {e : Sym2 V} :
    e ∈ insideEdges Q i ↔ ∃ a : Request J, a.val.1 = i ∧ e ∈ used (Q a) := by
  constructor
  · intro he
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp he
    by_cases h : different J (i,j)
    · rw [fill_true Q h] at hj
      exact ⟨⟨(i,j),h⟩,rfl,hj⟩
    · rw [fill_false Q h] at hj
      simp [used] at hj
  · rintro ⟨⟨⟨i,j⟩,h⟩,rfl,he⟩
    have hi := on_cycle (J := J) ⟨(i,j),h⟩
    refine mem_biUnion.mpr ⟨j,List.mem_toFinset.mpr hi,?_⟩
    rw [fill_true Q h]
    exact he

theorem Routed.lift_one (hr : Routed J Q) (i : Fin m)
    (hR : ∀ e ∈ R, e ∈ G.edgeSet) (inj : Set.InjOn (Sym2.map π) R) :
    Cycle G (outerEdges J i ∪ insideEdges Q i) := by
  refine (J i).ports.realize (J i).cycle hR inj (fill Q i) ?_ ?_ ?_
  · intro j
    by_cases h : different J (i,j)
    · rw [fill_true Q h]
      exact hr.simple _
    · rw [fill_false Q h]
      simp
  · intro j _
    by_cases h : different J (i,j)
    · rw [fill_true Q h]
      exact hr.avoid _
    · rw [fill_false Q h]
      simp [inside]
  · intro j _ k _ hjk
    by_cases h : different J (i,j)
    · rw [fill_true Q h]
      by_cases h' : different J (i,k)
      · rw [fill_true Q h']
        exact hr.team _ _ (fun e => hjk (congrArg (fun a : Request J => a.val.2) e)) rfl
      · rw [fill_false Q h']
        simp [inside]
    · rw [fill_false Q h]
      simp [inside]

theorem Routed.apart_cycles (hr : Routed J Q)
    (hd : Pairwise fun i j => Disjoint (used (J i).walk) (used (J j).walk)) :
    Pairwise fun i j => Disjoint (outerEdges J i ∪ insideEdges Q i)
      (outerEdges J j ∪ insideEdges Q j) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro e hi hj
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
  · exact Finset.disjoint_left.mp (hd hij) (mem_filter.mp hi).2 (mem_filter.mp hj).2
  · obtain ⟨a,_,ha⟩ := inside_iff.mp hj
    exact Finset.disjoint_left.mp (hr.fresh a) ha (mem_filter.mp hi).1
  · obtain ⟨a,_,ha⟩ := inside_iff.mp hi
    exact Finset.disjoint_left.mp (hr.fresh a) ha (mem_filter.mp hj).1
  · obtain ⟨a,ha,ha'⟩ := inside_iff.mp hi
    obtain ⟨b,hb,hb'⟩ := inside_iff.mp hj
    exact Finset.disjoint_left.mp (hr.apart
      (show a ≠ b by rintro rfl; exact hij (ha.symm.trans hb))) ha' hb'

variable [Fintype W]

theorem Routed.lift_all (hr : Routed J Q)
    (hR : ∀ e ∈ R, e ∈ G.edgeSet) (inj : Set.InjOn (Sym2.map π) R)
    (hd : Pairwise fun i j => Disjoint (used (J i).walk) (used (J j).walk)) :
    Cover G (R.filter (fun e => ∃ i, Sym2.map π e ∈ used (J i).walk) ∪
      edges univ Q) m ∧ Disjoint (edges univ Q) R := by
  refine ⟨⟨_,fun i => hr.lift_one i hR inj,hr.apart_cycles hd,?_⟩,?_⟩
  · ext e
    simp only [mem_union,mem_filter,edges,mem_biUnion,mem_univ,true_and,outerEdges,inside_iff]
    constructor
    · rintro (⟨he,i,hi⟩|⟨a,ha⟩)
      · exact ⟨i,Or.inl ⟨he,hi⟩⟩
      · exact ⟨a.val.1,Or.inr ⟨a,rfl,ha⟩⟩
    · rintro ⟨i,⟨he,hi⟩|⟨a,_,ha⟩⟩
      · exact Or.inl ⟨he,i,hi⟩
      · exact Or.inr ⟨a,ha⟩
  · apply Finset.disjoint_left.mpr
    intro e he hm
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp he
    exact Finset.disjoint_left.mp (hr.fresh a) ha hm

variable [Fintype V] {K : SimpleGraph V} [DecidableRel K.Adj] {Z : Finset V} {k d L : ℕ}

/-- One common routing graph, disjoint from all representative edges.
Only the degree at vertices giving nontrivial demands is constrained. -/
theorem pack (P : Supply K Z d L) (sub : K ≤ G)
    (hR : ∀ e ∈ R, e ∈ G.edgeSet) (free : ∀ e ∈ R, e ∉ K.edgeSet)
    (inj : Set.InjOn (Sym2.map π) R)
    (hd : Pairwise fun i j => Disjoint (used (J i).walk) (used (J j).walk))
    (bound : ∀ v, starts J v → (adjacentIn R v).card ≤ k)
    (hmin : 32 ≤ d)
    (hwidth : 16*(k+2*Fintype.card W + Fintype.card W*L + 1) ≤ d)
    (harea : 64*(Fintype.card V*k*L) ≤ d*d) :
    ∃ E : Finset (Sym2 V), (∀ e ∈ E, e ∈ K.edgeSet) ∧
      Cover G (R.filter (fun e => ∃ i, Sym2.map π e ∈ used (J i).walk) ∪ E) m ∧
      Disjoint E R ∧ (∀ v, 4*(adjacentIn E v).card ≤ d+8+4*k) := by
  have cost := loads hd bound (univ : Finset (Request J))
  have hv := volume _ univ cost (fun _ _ => mem_univ _)
  rw [card_univ] at hv
  obtain ⟨Q,hQ,hdeg⟩ := P.pack (job J) univ ∅ (Δ := 0) (z := 2*Fintype.card W)
    (b := Fintype.card W) hmin (by simpa using hwidth)
    ((Nat.mul_le_mul_left 64 (Nat.mul_le_mul_right L hv)).trans harea)
    cost (by simp [adjacentIn]) (fun a _ => (J a.val.1).ports.ends_size)
    (fun a _ => team_size univ a)
  let T : Paths G (job J) := fun a => (Q a).mapLe sub
  have eq (a) : used (T a) = used (Q a) := by
    simp only [T,used,Walk.edges_mapLe_eq_edges]
  have ineq (a) : inside (T a) = inside (Q a) := by
    simp only [T,inside,Walk.support_mapLe_eq_support]
  have hr : Routed J T := by
    refine ⟨fun a => (Walk.isPath_mapLe sub).mpr (hQ.valid a (mem_univ _)).simple,
      ?_,?_,?_,?_⟩
    · intro a
      rw [eq]
      exact Finset.disjoint_left.mpr fun e he h =>
        free e h ((Q a).edges_subset_edgeSet (mem_used.mp he))
    · intro a
      rw [ineq]
      exact (hQ.valid a (mem_univ _)).avoids
    · intro a b hab
      rw [eq,eq]
      exact hQ.separate _ (mem_univ _) _ (mem_univ _) hab
    · intro a b hab ht
      rw [ineq,ineq]
      exact hQ.teams _ (mem_univ _) _ (mem_univ _) hab ht
  have edge_eq : edges univ T = edges univ Q := by simp only [edges,eq]
  obtain ⟨hc,hf⟩ := hr.lift_all hR inj hd
  rw [edge_eq] at hc hf
  refine ⟨edges univ Q,?_,hc,hf,hdeg⟩
  intro e he
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
  exact (Q i).edges_subset_edgeSet (mem_used.mp hi)


/-- Given a cycle cover of an arbitrary subset C of quotient edges, lift
it using one common supply. The representatives outside C are left untouched. -/
theorem lift_cover (P : Supply K Z d L) (sub : K ≤ G)
    (hR : ∀ e ∈ R, e ∈ G.edgeSet) (free : ∀ e ∈ R, e ∉ K.edgeSet)
    (surj : Function.Surjective π) (inj : Set.InjOn (Sym2.map π) R)
    {C : Finset (Sym2 W)} (hc : Cover H C m)
    (rep : ∀ e ∈ C, ∃ r ∈ R, Sym2.map π r = e)
    (bound : ∀ v w, v ≠ w → π v = π w → (adjacentIn R v).card ≤ k)
    (hmin : 32 ≤ d)
    (hwidth : 16*(k+2*Fintype.card W + Fintype.card W*L + 1) ≤ d)
    (harea : 64*(Fintype.card V*k*L) ≤ d*d) :
    ∃ E : Finset (Sym2 V), (∀ e ∈ E, e ∈ K.edgeSet) ∧
      Cover G (R.filter (fun e => Sym2.map π e ∈ C) ∪ E) m ∧
      Disjoint E R ∧ (∀ v, 4*(adjacentIn E v).card ≤ d+8+4*k) := by
  obtain ⟨D,hD,hpair,rfl⟩ := hc
  have one (i : Fin m) := ring_of_cycle (hD i) surj (fun e he =>
    rep _ (mem_biUnion.mpr ⟨i,mem_univ _,he⟩))
  choose J hJ using one
  have hd : Pairwise fun i j => Disjoint (used (J i).walk) (used (J j).walk) := by
    intro i j hij
    rw [hJ,hJ]
    exact hpair hij
  have cap (v) (hv : starts J v) : (adjacentIn R v).card ≤ k := by
    obtain ⟨a,h⟩ := hv
    have eq : π (job J a).src = π (job J a).dst :=
      ((J a.val.1).ports.first a.val.2).trans ((J a.val.1).ports.last a.val.2).symm
    rcases h with rfl|rfl
    · exact bound _ _ (job J a).ne eq
    · exact bound _ _ (job J a).ne.symm eq.symm
  simpa only [hJ,mem_biUnion,mem_univ,true_and] using
    pack P sub hR free inj hd cap hmin hwidth harea

end PrefixSelection.Lift.Ring

end CyclePartitionProof
