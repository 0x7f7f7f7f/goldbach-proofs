import Conjectures.PaperProblems.CycleEdgeBudget.PrefixSelection.Folding
import Conjectures.PaperProblems.CycleEdgeBudget.PrefixSelection.Trim
import Conjectures.PaperProblems.CycleEdgeBudget.PrefixSelection.Realize
import Conjectures.PaperProblems.CycleEdgeBudget.PrefixSelection.Stability

namespace CyclePartitionProof

/-!
# Graph-level interfaces for a folded batch

The quotient map gives the original representatives and the endpoint
degree estimate required by the simultaneous routing lemma. Each heavy
bipartite side is also prepared, with its separate trimming budget.
-/

open Finset SimpleGraph

namespace PrefixSelection.Folding

open PrefixSelection.Routing

variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {a : ℕ} {c : V → I} {C : Finset I} {f : V → V}

noncomputable def edgeList (J : SimpleGraph V) : Finset (Sym2 V) := by
  classical
  exact J.edgeFinset

omit [DecidableEq V] in
@[simp] lemma in_edgeList (J : SimpleGraph V) (e : Sym2 V) :
    e ∈ edgeList J ↔ e ∈ J.edgeSet := by
  classical
  exact J.mem_edgeFinset

/-- The path endpoints are in the active class. Zero-length paths can
be ignored, and the cost includes all leftover singleton edges. -/
structure SidePlan (G : SimpleGraph V) (X : Finset V) (E : Finset (Sym2 V)) where
  m : ℕ
  first : Fin m → V
  last : Fin m → V
  walk : ∀ i, G.Walk (first i) (last i)
  good : ∀ i, (walk i).IsPath ∧ first i ∈ X ∧ last i ∈ X ∧ used (walk i) ⊆ E
  apart : Pairwise fun i j => Disjoint (used (walk i)) (used (walk j))
  cost : 32 * (m + (E \ univ.biUnion (fun i => used (walk i))).card) ≤ 35 * X.card

theorem Partition.trim (h : Partition G c C a) {i : I} (hi : i ∈ C) :
    Nonempty (SidePlan G (fibre c i) (edgeList (side G c a i))) := by
  have sub : edgeList (side G c a i) ⊆ G.edgeFinset := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have ha : (side G c a i).Adj u v := (in_edgeList _ _).mp he
      exact G.mem_edgeFinset.mpr ha.1
  have hs : Trim.Side (edgeList (side G c a i)) (fibre c i) (heavy G c a i) := by
    intro u v he
    have ha : (side G c a i).Adj u v := (in_edgeList _ _).mp he
    exact ha.2.imp (fun h => mem_fibre.mpr h.1) (fun h => ⟨h.2,mem_fibre.mpr h.1⟩)
  obtain ⟨m,x,y,p,hm,good,apart,left⟩ := Trim.prepare hs sub
  have size := h.size _ hi
  exact ⟨⟨m,x,y,p,good,apart,by omega⟩⟩

lemma project_surjective (f : V → V) : Function.Surjective (project f) := by
  intro w
  obtain ⟨v,_,hv⟩ := mem_image.mp w.property
  exact ⟨v,Subtype.ext hv⟩

theorem Legal.degree_at_collision (h : Legal (retained G c C a) c C 15 f)
    (hd : ∀ i ∈ C, ∀ u, c u = i → G.degree u ≤ a)
    (v w : V) (hne : v ≠ w) (he : project f v = project f w) :
    (adjacentIn (edgeList (retained G c C a)) v).card ≤ a := by
  have eq : f v = f w := congrArg Subtype.val he
  have same : c v = c w := (h.colour v).symm.trans ((congrArg c eq).trans (h.colour w))
  have act : c v ∈ C := by
    by_contra hv
    have hw : c w ∉ C := same ▸ hv
    exact hne ((h.outside v hv).symm.trans (eq.trans (h.outside w hw)))
  apply le_trans _ (hd _ act v rfl)
  rw [← G.card_neighborFinset_eq_degree]
  apply card_le_card
  intro u hu
  have he : (retained G c C a).Adj v u :=
    (in_edgeList _ _).mp (mem_adjacentIn.mp hu)
  exact (G.mem_neighborFinset v u).mpr he.1

/-- All the cycles using a single batch and a common routing graph.
The supply is charged only for nontrivial identifications. Its graph
may be on the full vertex type and must avoid the retained edges. -/
theorem Legal.lift (h : Legal (retained G c C a) c C 15 f)
    (hd : ∀ i ∈ C, ∀ u, c u = i → G.degree u ≤ a)
    {K J : SimpleGraph V} [DecidableRel K.Adj]
    {Z : Finset V} {d L m : ℕ} (P : Supply K Z d L)
    (hg : G ≤ J) (hk : K ≤ J)
    (free : ∀ e ∈ (retained G c C a).edgeSet, e ∉ K.edgeSet)
    {D : Finset (Sym2 ↥(carrier f))}
    (hc : Cover (quotient (retained G c C a) f) D m)
    (hmin : 32 ≤ d)
    (hwidth : 16*(a+2*Fintype.card V + Fintype.card V*L + 1) ≤ d)
    (harea : 64*(Fintype.card V*a*L) ≤ d*d) :
    ∃ E : Finset (Sym2 V), (∀ e ∈ E, e ∈ K.edgeSet) ∧
      Cover J ((edgeList (retained G c C a)).filter
        (fun e => Sym2.map (project f) e ∈ D) ∪ E) m ∧
      Disjoint E (edgeList (retained G c C a)) ∧
      ∀ v, 4*(adjacentIn E v).card ≤ d+8+4*a := by
  classical
  have hb := h.edge_bijective
  have hR : ∀ e ∈ edgeList (retained G c C a), e ∈ J.edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hu : (retained G c C a).Adj u v := (in_edgeList _ _).mp he
      exact hg hu.1
  have hinj : Set.InjOn (Sym2.map (project f)) ↑(edgeList (retained G c C a)) :=
    fun _ he _ hf heq => hb.injOn ((in_edgeList _ _).mp he) ((in_edgeList _ _).mp hf) heq
  have rep (e) (he : e ∈ D) :
      ∃ r ∈ edgeList (retained G c C a), Sym2.map (project f) r = e := by
    obtain ⟨r,hr,eq⟩ := hb.surjOn
      ((quotient (retained G c C a) f).mem_edgeFinset.mp (hc.subset he))
    exact ⟨_,(in_edgeList _ _).mpr hr,eq⟩
  have ht : Fintype.card ↥(carrier f) ≤ Fintype.card V :=
    Fintype.card_le_of_surjective _ (project_surjective f)
  have hm := Nat.mul_le_mul_right L ht
  exact Lift.Ring.lift_cover P hk hR (fun e he => free e ((in_edgeList _ _).mp he))
    (project_surjective f) hinj hc rep (h.degree_at_collision hd) hmin (by omega) harea

/-- A simple quotient, sufficient order savings and all heavy-side plans.
The theorem above can be applied to the legal map in this conclusion. -/
theorem batch (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → I)
    (C : Finset I) {a : ℕ} (ha : 1 ≤ a)
    (hd : ∀ i ∈ C, ∀ u, c u = i → G.degree u ≤ a)
    (wide : ∀ i ∈ C, 16384000*a^2 ≤ (fibre c i).card) :
    Partition G c C a ∧
    (∀ i ∈ C, Nonempty (SidePlan G (fibre c i) (edgeList (side G c a i)))) ∧
    ∃ f : V → V, Legal (retained G c C a) c C 15 f ∧
      1000 * Fintype.card ↥(carrier f) + 936 * (active c C).card ≤
        1000 * Fintype.card V := by
  obtain ⟨h,f,hf,_,hs⟩ := prepare G c C ha hd wide
  exact ⟨h,fun _ hi => h.trim hi,f,hf,hs⟩

end PrefixSelection.Folding

end CyclePartitionProof
