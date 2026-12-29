import Conjectures.PaperProblems.CycleEdgeBudget.PrefixSelection.Lift

namespace CyclePartitionProof

/-!
# Reading quotient edges and their incidence requests

A prescribed representative of every oriented quotient edge determines
the entry and exit at each vertex of a simple quotient cycle. Distinct
entries and exits are the only pairs that need a routed path.
-/

open SimpleGraph Finset

namespace PrefixSelection.Lift

open PrefixSelection.Routing

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {G : SimpleGraph V}
  {H : SimpleGraph W} {u v : W} {R : Finset (Sym2 V)} {π : V → W}

omit [DecidableEq V] [DecidableEq W] in
lemma prescribe {α : Type*} (surj : Function.Surjective π) {L : List α}
    (key : α → W) (hn : (L.map key).Nodup) (value : ∀ a ∈ L, V)
    (ok : ∀ a (h : a ∈ L), π (value a h) = key a) :
    ∃ f : W → V, Function.RightInverse f π ∧ ∀ a (h : a ∈ L), f (key a) = value a h := by
  have choice (i : W) :
      ∃ y : V, π y = i ∧ ∀ a (h : a ∈ L), key a = i → y = value a h := by
    by_cases hi : ∃ a ∈ L, key a = i
    · obtain ⟨a,ha,rfl⟩ := hi
      refine ⟨value a ha,ok a ha,?_⟩
      intro b hb he
      obtain rfl := List.inj_on_of_nodup_map hn hb ha he
      rfl
    · obtain ⟨y,hy⟩ := surj i
      exact ⟨y,hy,fun a ha he => (hi ⟨a,ha,he⟩).elim⟩
  choose f hf using choice
  exact ⟨f,fun i => (hf i).1,fun a ha => (hf _).2 _ ha rfl⟩

omit [DecidableEq V] [DecidableEq W] in
lemma dart_chain (p : H.Walk u v) (A : W → W → Prop)
    (h : ∀ d ∈ p.darts, A d.fst d.snd) : p.support.IsChain A := by
  induction p with
  | nil => simp
  | @cons x y z ha p ih =>
    have ht := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    rw [Walk.support_cons,← p.cons_tail_support,List.isChain_cons_cons,p.cons_tail_support]
    exact ⟨h _ (by rw [Walk.darts_cons]; exact List.mem_cons_self),ht⟩

structure Ports (p : H.Walk u v) (π : V → W) (R : Finset (Sym2 V)) where
  entry : W → V
  exit : W → V
  first : Function.RightInverse entry π
  last : Function.RightInverse exit π
  edges : ∀ d ∈ p.darts, s(exit d.fst,entry d.snd) ∈ R

omit [DecidableEq V] in
theorem ports {p : H.Walk u u} (hp : p.IsCycle)
    (surj : Function.Surjective π)
    (hrep : ∀ e ∈ used p, ∃ r ∈ R, Sym2.map π r = e) : Nonempty (Ports p π R) := by
  have orient (d : H.Dart) (hd : d ∈ p.darts) :
      ∃ a b, π a = d.fst ∧ π b = d.snd ∧ s(a,b) ∈ R := by
    obtain ⟨r,hr,he⟩ := hrep d.edge (mem_used.mpr (Walk.edge_mem_edges_of_mem_darts hd))
    induction r using Sym2.ind with
    | _ a b =>
      change s(π a,π b) = s(d.fst,d.snd) at he
      rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩|⟨ha,hb⟩
      · exact ⟨a,b,ha,hb,hr⟩
      · exact ⟨b,a,hb,ha,Sym2.eq_swap ▸ hr⟩
  choose a b hab using orient
  obtain ⟨exit,hx,he⟩ := prescribe (L := p.darts) surj (fun d => d.fst)
    (by rw [p.map_fst_darts]; exact hp.nodup_dropLast_support)
    a (fun d hd => (hab d hd).1)
  obtain ⟨entry,hn,hi⟩ := prescribe (L := p.darts) surj (fun d => d.snd)
    (by rw [p.map_snd_darts]; exact hp.support_nodup)
    b (fun d hd => (hab d hd).2.1)
  refine ⟨⟨entry,exit,hn,hx,?_⟩⟩
  intro d hd
  rw [he d hd,hi d hd]
  exact (hab d hd).2.2

namespace Ports

variable {p : H.Walk u u}

def ends (P : Ports p π R) :=
  p.support.toFinset.image P.entry ∪ p.support.toFinset.image P.exit

lemma ends_size [Fintype W] (P : Ports p π R) :
    P.ends.card ≤ 2*Fintype.card W := by
  apply (card_union_le _ _).trans
  have h := card_le_univ p.support.toFinset
  exact (Nat.add_le_add card_image_le card_image_le).trans (by omega)

abbrev Connect (P : Ports p π R) (G : SimpleGraph V) :=
  ∀ i, G.Walk (P.entry i) (P.exit i)

omit [DecidableEq W] in
lemma separate {P : Ports p π R} {C : P.Connect G}
    {i j : W} (hne : i ≠ j)
    (hi : ∀ z ∈ inside (C i), z ≠ P.entry j ∧ z ≠ P.exit j)
    (hj : ∀ z ∈ inside (C j), z ≠ P.entry i ∧ z ≠ P.exit i)
    (hh : Disjoint (inside (C i)) (inside (C j))) :
    (C i).support.Disjoint (C j).support := by
  intro z hz hz'
  by_cases h1 : z ∈ inside (C i)
  · obtain ⟨hf,hl⟩ := hi z h1
    exact Finset.disjoint_left.mp hh h1 (mem_inside.mpr ⟨hl,hf,hz'⟩)
  by_cases h2 : z ∈ inside (C j)
  · obtain ⟨hf,hl⟩ := hj z h2
    exact h1 (mem_inside.mpr ⟨hl,hf,hz⟩)
  have proj (k) (hs : z ∈ (C k).support) (hn : z ∉ inside (C k)) : π z = k := by
    by_cases he : z = P.entry k
    · exact (congrArg π he).trans (P.first k)
    by_cases he' : z = P.exit k
    · exact (congrArg π he').trans (P.last k)
    exact (hn (mem_inside.mpr ⟨he',he,hs⟩)).elim
  exact hne ((proj i hz h1).symm.trans (proj j hz' h2))

theorem realize (P : Ports p π R) (hp : p.IsCycle)
    (hR : ∀ e ∈ R, e ∈ G.edgeSet) (inj : Set.InjOn (Sym2.map π) R)
    (C : P.Connect G) (hs : ∀ i, (C i).IsPath)
    (avoid : ∀ i ∈ p.support, Disjoint (inside (C i)) P.ends)
    (sep : ∀ i ∈ p.support, ∀ j ∈ p.support, i ≠ j → Disjoint (inside (C i)) (inside (C j))) :
    Cycle G (R.filter (fun e => Sym2.map π e ∈ used p) ∪
      p.support.toFinset.biUnion (fun i => used (C i))) := by
  let B (i : W) : Block G := ⟨_,_,C i,hs i⟩
  have chain : p.support.IsChain (HasRep B π R) := by
    apply dart_chain
    intro d hd
    refine ⟨P.edges d hd,?_⟩
    change s(π (P.exit d.fst),π (P.entry d.snd)) = _
    rw [P.last,P.first]
  have off (i) (hi : i ∈ p.support) (j) (hj : j ∈ p.support) :
      ∀ z ∈ inside (C i), z ≠ P.entry j ∧ z ≠ P.exit j := by
    intro z hz
    have hv := Finset.disjoint_left.mp (avoid i hi) hz
    have hj' := List.mem_toFinset.mpr hj
    exact ⟨fun h => hv (mem_union_left _ (mem_image.mpr ⟨j,hj',h.symm⟩)),
      fun h => hv (mem_union_right _ (mem_image.mpr ⟨j,hj',h.symm⟩))⟩
  exact lift hp B hR inj chain (fun i hi j hj hij =>
    separate (C := C) hij (off i hi j hj) (off j hj i hi) (sep i hi j hj hij))


omit [DecidableEq W] [DecidableEq V] in
lemma both_darts (hp : p.IsCycle) {i : W} (hi : i ∈ p.support) :
    (∃ d ∈ p.darts, d.fst = i) ∧ (∃ d ∈ p.darts, d.snd = i) := by
  have hs : i ∈ p.support.tail := by
    by_cases he : i = u
    · subst i
      exact p.end_mem_tail_support hp.not_nil
    · rw [← p.cons_tail_support] at hi
      exact (List.mem_cons.mp hi).resolve_left he
  have hf : i ∈ p.support.dropLast := p.tail_support_perm_dropLast_support.mem_iff.mp hs
  exact ⟨List.mem_map.mp (p.map_fst_darts.symm ▸ hf),
    List.mem_map.mp (p.map_snd_darts.symm ▸ hs)⟩

omit [DecidableEq V] in
lemma charge (P : Ports p π R) (hp : p.IsCycle)
    {i : W} (hi : i ∈ p.support) {z : V} (hz : z = P.entry i ∨ z = P.exit i) :
    π z = i ∧ ∃ w, s(z,w) ∈ R ∧ Sym2.map π s(z,w) ∈ used p := by
  obtain ⟨⟨a,ha,hf⟩,⟨b,hb,hs⟩⟩ := both_darts hp hi
  rcases hz with rfl|rfl
  · refine ⟨P.first _,P.exit b.fst,?_,?_⟩
    · rw [Sym2.eq_swap,← hs]
      exact P.edges b hb
    · rw [Sym2.eq_swap,← hs]
      change s(π (P.exit b.fst),π (P.entry b.snd)) ∈ used p
      rw [P.last,P.first]
      exact mem_used.mpr (Walk.edge_mem_edges_of_mem_darts hb)
  · refine ⟨P.last _,P.entry a.snd,?_,?_⟩
    · rw [← hf]
      exact P.edges a ha
    · rw [← hf]
      change s(π (P.exit a.fst),π (P.entry a.snd)) ∈ used p
      rw [P.last,P.first]
      exact mem_used.mpr (Walk.edge_mem_edges_of_mem_darts ha)

end Ports
end PrefixSelection.Lift

end CyclePartitionProof
