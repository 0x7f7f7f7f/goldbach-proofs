import Conjectures.PaperProblems.CycleEdgeBudget.PrefixSelection.Reservoirs

namespace CyclePartitionProof

/-!
# Closing a family of paths without creating repeated vertices

Close the paths through a reservoir. Cycles are genuine simple graph
walks, with undirected edge multiplicities checked via disjoint finite sets.
-/

open Finset SimpleGraph

namespace PrefixSelection.Routing

variable {V I : Type*} [DecidableEq V] {G : SimpleGraph V} {x y : V}
  {Z W : Finset V} {F : Finset (Sym2 V)} {d L : ℕ}

def Touches (Z : Finset V) (e : Sym2 V) : Prop := ∃ v ∈ Z, v ∈ e

def Internal (Z : Finset V) (e : Sym2 V) : Prop := ∀ v ∈ e, v ∈ Z

def Clear (Z : Finset V) (p : G.Walk x y) : Prop := ∀ v ∈ p.support, v ∉ Z

omit [DecidableEq V] in
theorem clear_ends {p : G.Walk x y} (hc : Clear Z p) : x ∉ Z ∧ y ∉ Z :=
  ⟨hc x p.start_mem_support,hc y p.end_mem_support⟩

theorem clear_edge {p : G.Walk x y} (hc : Clear Z p) {e : Sym2 V}
    (he : e ∈ used p) : ¬ Touches Z e := by
  rintro ⟨v,hv,hve⟩
  exact hc _ (Walk.mem_support_iff_exists_mem_edges.mpr
    (Or.inr ⟨e,mem_used.mp he,hve⟩)) hv

omit [DecidableEq V] in
theorem tail_ne {p : G.Walk x y} (hp : p.IsPath) {v : V} (hv : v ∈ p.support.tail) :
    v ≠ x := by
  rintro rfl
  have := hp.support_nodup
  rw [← p.cons_tail_support,List.nodup_cons] at this
  exact this.1 hv

theorem Good.touches {p : G.Walk x y} (h : Good Z W F L p) {e : Sym2 V}
    (he : e ∈ used p) : Touches Z e := by
  induction e using Sym2.ind with
  | _ u v =>
    have hu := p.fst_mem_support_of_mem_edges (mem_used.mp he)
    have hv := p.snd_mem_support_of_mem_edges (mem_used.mp he)
    by_cases h1 : u ∈ inside p
    · exact ⟨u, h.sampled h1, by simp⟩
    by_cases h2 : v ∈ inside p
    · exact ⟨v, h.sampled h2, by simp⟩
    have hn := (p.adj_of_mem_edges (mem_used.mp he)).ne
    have hxy : s(u,v) = s(x,y) := by
      rw [Sym2.eq_iff]
      simp only [mem_inside] at h1 h2
      grind
    have hlen := h.simple.length_eq_one_of_mem_edges (hxy ▸ mem_used.mp he)
    have := h.low
    omega

theorem joined_cycle {p q : G.Walk x y} (hc : Clear Z p)
    (hp : p.IsPath) (hq : q.IsPath) (hl : 2 ≤ q.length) (hs : inside q ⊆ Z) :
    (p.append q.reverse).IsCycle := by
  have hr := q.isPath_reverse_iff.mpr hq
  apply hp.isCycle_append hr _ (Or.inr (by rw [Walk.length_reverse]; omega))
  intro v hv hw
  have hx := tail_ne hp hv
  have hy := tail_ne hr hw
  have hm : v ∈ q.support := by
    simpa using (List.mem_of_mem_tail hw : v ∈ q.reverse.support)
  exact hc _ (List.mem_of_mem_tail hv) (hs (mem_inside.mpr ⟨hy,hx,hm⟩))

theorem joined_edges {p q : G.Walk x y} :
    used (p.append q.reverse) = used p ∪ used q := by
  ext
  simp

def Cycle (G : SimpleGraph V) (C : Finset (Sym2 V)) : Prop :=
  ∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ C = used p

def Cover (G : SimpleGraph V) (E : Finset (Sym2 V)) (m : ℕ) : Prop :=
  ∃ C : Fin m → Finset (Sym2 V), (∀ i, Cycle G (C i)) ∧
    (Pairwise fun i j => Disjoint (C i) (C j)) ∧ E = univ.biUnion C

variable {m : ℕ} {q : Fin m → Demand V (Fin m)}
  {P : Paths G q} {E : Finset (Sym2 V)}

structure OpenFamily (G : SimpleGraph V) (Z : Finset V) (E : Finset (Sym2 V))
    (q : Fin m → Demand V (Fin m)) (P : Paths G q) : Prop where
  labels : ∀ i, (q i).team = i
  allow : ∀ i, (q i).avoid = ∅
  outside : ∀ i, Clear Z (P i)
  simple : ∀ i, (P i).IsPath
  apart : Pairwise fun i j => Disjoint (used (P i)) (used (P j))
  covers : E = edges univ P

theorem OpenFamily.clear (H : OpenFamily G Z E q P) {e : Sym2 V}
    (he : e ∈ E) : ¬ Touches Z e := by
  rw [H.covers] at he
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
  exact clear_edge (H.outside i) hi

theorem OpenFamily.complete (H : OpenFamily G Z E q P) (Q : Paths G q)
    (simple : ∀ i, (Q i).IsPath) (len : ∀ i, 2 ≤ (Q i).length)
    (inner : ∀ i, inside (Q i) ⊆ Z)
    (apart : Pairwise fun i j => Disjoint (used (Q i)) (used (Q j)))
    (touch : ∀ e ∈ edges univ Q, Touches Z e) :
    Cover G (E ∪ edges univ Q) m := by
  let C (i : Fin m) := used (P i) ∪ used (Q i)
  have cross (i j : Fin m) : Disjoint (used (P i)) (used (Q j)) := by
    refine Finset.disjoint_left.mpr fun _ hi hj => clear_edge (H.outside i) hi ?_
    exact touch _ (mem_biUnion.mpr ⟨j,mem_univ _,hj⟩)
  refine ⟨C,?_,?_,?_⟩
  · intro i
    exact ⟨_,_,joined_cycle (H.outside i) (H.simple i) (simple i) (len i) (inner i),
      joined_edges.symm⟩
  · intro i j hij
    apply Finset.disjoint_union_left.mpr
    exact ⟨Finset.disjoint_union_right.mpr ⟨H.apart hij,cross i j⟩,
      Finset.disjoint_union_right.mpr ⟨(cross j i).symm,apart hij⟩⟩
  · rw [H.covers]
    ext e
    simp [C,edges,exists_or]

variable [Fintype V] [DecidableRel G.Adj] {k Δ : ℕ}

theorem Supply.close (S : Supply G Z d L) (H : OpenFamily G Z E q P)
    (hmin : 32 ≤ d) (hwidth : 16*(k+Δ+L+1) ≤ d)
    (harea : 64*(m*L) ≤ d*d)
    (hload : ∀ v, hits q univ v ≤ k) (hF : ∀ v, (adjacentIn F v).card ≤ Δ) :
    ∃ R : Finset (Sym2 V), Cover G (E ∪ R) m ∧ Disjoint R F ∧
      (∀ e ∈ R, Touches Z e) ∧ (∀ v, 4*(adjacentIn R v).card ≤ d+8+4*k) := by
  obtain ⟨Q,hQ,hdeg⟩ := S.pack q univ F (b := 1) (z := 0) hmin
    (by simpa using hwidth) (by simpa using harea) hload hF
    (by simp [H.allow]) (by
      intro i _
      exact card_le_one.mpr (fun j hj l hl => by
        simpa [H.labels] using ((mem_filter.mp hj).2.symm.trans (mem_filter.mp hl).2)))
  have ht (e) (he : e ∈ edges univ Q) : Touches Z e := by
    obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp he
    exact (hQ.valid i hi).touches hi'
  refine ⟨edges univ Q,H.complete Q (fun i => (hQ.valid i (mem_univ _)).simple)
    (fun i => (hQ.valid i (mem_univ _)).low)
    (fun i => (hQ.valid i (mem_univ _)).sampled)
    (fun i j => hQ.separate i (mem_univ _) j (mem_univ _)) ht,?_,ht,hdeg⟩
  refine Finset.disjoint_left.mpr ?_
  intro e he hf
  obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp he
  exact Finset.disjoint_left.mp (hQ.valid i hi).fresh hi' hf

end PrefixSelection.Routing

end CyclePartitionProof
