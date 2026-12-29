import Mathlib
import Conjectures.PaperProblems.CycleEdgeBudget.EGReview.Greedy

namespace CyclePartitionProof

/-! Joining partitions of edge-disjoint graphs and transporting across vertex embeddings. -/

namespace EGReview
open SimpleGraph Finset

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {G H : SimpleGraph V} {m n : ℕ}

private theorem good_mono {S : Finset (Sym2 V)} (hle : G ≤ H)
    (h : S.card = 1 ∨ ∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ S = p.edges.toFinset) :
    S.card = 1 ∨ ∃ (x : V) (p : H.Walk x x), p.IsCycle ∧ S = p.edges.toFinset := by
  rcases h with he | ⟨x, p, hp, hs⟩
  · exact .inl he
  · exact .inr ⟨x, p.mapLe hle, (Walk.isCycle_mapLe hle).mpr hp,
      by rw [Walk.edges_mapLe_eq_edges, hs]⟩

/-- Partitions of disjoint graphs on the same carrier can be concatenated. -/
theorem Parts.sup (hG : Parts G m) (hH : Parts H n) (hd : Disjoint G H) :
    Parts (G ⊔ H) (m + n) := by
  obtain ⟨L, hl, hL, coverL, goodL⟩ := hG
  obtain ⟨K, hk, hK, coverK, goodK⟩ := hH
  refine ⟨L ++ K, by rw [List.length_append]; exact Nat.add_le_add hl hk,
    List.pairwise_append.mpr ⟨hL, hK, ?_⟩, ?_, ?_⟩
  · intro A ha B hb
    exact disjoint_left.mpr fun e hae hbe =>
      Set.disjoint_left.mp (disjoint_edgeSet.mpr hd) ((coverL e).mpr ⟨A, ha, hae⟩)
        ((coverK e).mpr ⟨B, hb, hbe⟩)
  · intro e
    rw [edgeSet_sup, Set.mem_union, coverL, coverK]
    simp only [List.mem_append, or_and_right, exists_or]
  · intro A ha
    rcases List.mem_append.mp ha with ha | ha
    · exact good_mono le_sup_left (goodL A ha)
    · exact good_mono le_sup_right (goodK A ha)

/-- The empty graph needs no parts. -/
theorem Parts.empty : Parts (⊥ : SimpleGraph V) 0 :=
  ⟨[], le_rfl, .nil, by simp, by simp⟩

/-- An injective relabelling preserves disjointness and simple cycles. -/
theorem Parts.map (h : Parts G n) (f : V ↪ W) : Parts (G.map f) n := by
  let F : G →g G.map f := SimpleGraph.Hom.map f G (fun he => f.injective.ne he.ne)
  have hF : Function.Injective F := f.injective
  obtain ⟨L, hl, hL, cover, good⟩ := h
  refine ⟨L.map (fun S => S.map f.sym2Map), by simpa using hl, ?_, ?_, ?_⟩
  · simpa only [List.pairwise_map, Finset.disjoint_map] using hL
  · intro e
    rw [edgeSet_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨S, hs, has⟩ := (cover a).mp ha
      exact ⟨S.map f.sym2Map, List.mem_map.mpr ⟨S, hs, rfl⟩, mem_map.mpr ⟨a, has, rfl⟩⟩
    · rintro ⟨T, ht, het⟩
      obtain ⟨S, hs, rfl⟩ := List.mem_map.mp ht
      obtain ⟨a, ha, rfl⟩ := mem_map.mp het
      exact ⟨a, (cover a).mpr ⟨S, hs, ha⟩, rfl⟩
  · intro T ht
    obtain ⟨S, hs, rfl⟩ := List.mem_map.mp ht
    rcases good S hs with he | ⟨x, p, hp, rfl⟩
    · exact .inl ((card_map _).trans he)
    · refine .inr ⟨F x, p.map F, (Walk.isCycle_map_iff_of_injective hF).mpr hp, ?_⟩
      ext e
      rw [Walk.edges_map, mem_map, List.mem_toFinset, List.mem_map]
      simp only [List.mem_toFinset]
      rfl

/-- A graph supported on a prescribed vertex set can be handled on that
smaller carrier, retaining isolated vertices in the cost if desired. -/
theorem Parts.of_induce {S : Set V} (h : Parts (G.induce S) n) (hs : G.support ⊆ S) :
    Parts G n := by
  have hm : Parts (G.induce S).spanningCoe n := h.map (Function.Embedding.subtype _)
  rwa [spanningCoe_induce_eq_self.mpr hs] at hm

end EGReview

end CyclePartitionProof
