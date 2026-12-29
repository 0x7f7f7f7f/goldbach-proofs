import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Cards.Swap

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Cards
open RTree Polynomial
open scoped Classical

namespace Subsets
open SimpleGraph Finset Cuts
variable {V : Type} [Fintype V]
variable {G : SimpleGraph V} {c : Finset V} {D : Finset (Sym2 V)} {u v : V}

/-- Inner, exterior and crossing edges of an actual vertex subset. -/
def inner (G : SimpleGraph V) (c : Finset V) := G.edgeFinset ∩ c.sym2
def outside (G : SimpleGraph V) (c : Finset V) := G.edgeFinset ∩ cᶜ.sym2
def frontier (G : SimpleGraph V) (c : Finset V) := G.edgeFinset \ (inner G c ∪ outside G c)

@[simp] theorem inner_iff : s(u,v) ∈ inner G c ↔ G.Adj u v ∧ u ∈ c ∧ v ∈ c := by
  simp [inner]

@[simp] theorem outside_iff : s(u,v) ∈ outside G c ↔ G.Adj u v ∧ u ∉ c ∧ v ∉ c := by
  simp [outside]

@[simp] theorem frontier_iff : s(u,v) ∈ frontier G c ↔
    G.Adj u v ∧ ((u ∈ c ∧ v ∉ c) ∨ (u ∉ c ∧ v ∈ c)) := by
  simp [frontier]
  tauto

theorem frontier_disjoint (G : SimpleGraph V) (c : Finset V) :
    Disjoint (frontier G c) (outside G c) := by
  apply Finset.disjoint_left.mpr
  intro e he ho
  exact (mem_sdiff.mp he).2 (mem_union.mpr (.inr ho))

theorem card_inner (G : SimpleGraph V) (c : Finset V) :
    (inner G c).card = (G.induce (↑c : Set V)).edgeFinset.card := by
  rw [inner, ← filter_edgeFinset_toFinset_subset, card_filter_edgeFinset_toFinset_subset]

theorem card_formula (h : G.IsTree) (hc : (G.induce (↑c : Set V)).Connected) :
    c.card + (frontier G c).card + (outside G c).card = Fintype.card V := by
  have hg := h.card_edgeFinset
  have hi : (inner G c).card + 1 = c.card := by
    have ht : (G.induce (↑c : Set V)).IsTree := ⟨hc,h.isAcyclic.induce _⟩
    rw [card_inner,ht.card_edgeFinset]
    exact Fintype.card_coe c
  have he : frontier G c ∪ outside G c = G.edgeFinset \ inner G c := by
    ext e
    induction e using Sym2.ind with
    | h u v => simp; tauto
  have hs : inner G c ⊆ G.edgeFinset := inter_subset_left
  have hd := card_union_of_disjoint (frontier_disjoint G c)
  rw [he,card_sdiff_of_subset hs] at hd
  have := card_le_card hs
  omega

theorem blocks_card (G : SimpleGraph V) : (blocks G).card = Nat.card G.ConnectedComponent := by
  let := Fintype.ofFinite G.ConnectedComponent
  let f := fun q : G.ConnectedComponent => univ.filter (fun v => v ∈ q.supp)
  have hf (u : V) : f (G.connectedComponentMk u) = block G u := by
    ext v
    simp only [f, mem_filter, mem_univ, true_and, ConnectedComponent.mem_supp_iff, mem_block]
    rw [eq_comm]
    exact ⟨ConnectedComponent.exact,ConnectedComponent.sound⟩
  have hinj : Function.Injective f := by
    intro r s hrs
    apply ConnectedComponent.supp_injective
    ext x
    have e := congrArg (fun t : Finset V => x ∈ t) hrs
    simpa [f] using e
  have he : blocks G = univ.image f := by
    ext t
    rw [mem_blocks,mem_image]
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨_,mem_univ _,hf u⟩
    rintro ⟨q,_,rfl⟩
    obtain ⟨u,hu⟩ := q.nonempty_supp
    exact ⟨u,by rw [← (ConnectedComponent.mem_supp_iff q u).mp hu,hf]⟩
  rw [he,card_image_of_injective _ hinj, card_univ,Nat.card_eq_fintype_card]

theorem cut_count (h : G.IsTree) (hd : D ⊆ G.edgeFinset) :
    (blocks (G.deleteEdges ↑D)).card = D.card + 1 := by
  have e := (h.isAcyclic.anti (deleteEdges_le (↑D))).ncard_edgeSet_add_card_connectedComponent
  have en : (G.deleteEdges ↑D).edgeSet.ncard = (G.deleteEdges ↑D).edgeFinset.card :=
    Set.ncard_eq_toFinset_card' _
  rw [en,edgeFinset_deleteEdges,
    card_sdiff_of_subset hd, Nat.card_eq_fintype_card (α:=V)] at e
  rw [blocks_card]
  have := h.card_edgeFinset
  have := card_le_card hd
  omega

theorem block_connected (h : G.IsTree) (hc : c ∈ blocks (G.deleteEdges ↑D)) :
    (G.induce (↑c : Set V)).Connected := by
  obtain ⟨v,hv⟩ := mem_blocks.mp hc
  have he (w : V) : w ∈ (↑c : Set V) ↔ (G.deleteEdges ↑D).Reachable v w := by
    change w ∈ c ↔ _
    rw [← hv,mem_block]
  exact (component_tree h.isAcyclic (deleteEdges_le (↑D)) _ he).connected

theorem frontier_forced (hc : c ∈ blocks (G.deleteEdges ↑D)) : frontier G c ⊆ D := by
  obtain ⟨x,rfl⟩ := mem_blocks.mp hc
  intro e
  induction e using Sym2.ind with
  | h v w =>
    intro he
    obtain ⟨h,h'⟩ := frontier_iff.mp he
    by_contra h0
    have ha : (G.deleteEdges ↑D).Adj v w := deleteEdges_adj.mpr ⟨h,h0⟩
    rcases h' with ⟨hv,hw⟩|⟨hv,hw⟩
    · exact hw (mem_block.mpr ((mem_block.mp hv).trans ha.reachable))
    exact hv (mem_block.mpr ((mem_block.mp hw).trans ha.symm.reachable))

theorem no_inner_cut (h : G.IsTree) (hc : c ∈ blocks (G.deleteEdges ↑D)) :
    Disjoint D (inner G c) := by
  obtain ⟨x,rfl⟩ := mem_blocks.mp hc
  apply Finset.disjoint_left.mpr
  intro e
  induction e using Sym2.ind with
  | h v w =>
    intro he h'
    obtain ⟨ha,hv,hw⟩ := inner_iff.mp h'
    have hh := (mem_block.mp hv).symm.trans (mem_block.mp hw)
    have hn := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp h.isAcyclic ha)
    apply hn
    exact hh.mono (deleteEdges_anti (Set.singleton_subset_iff.mpr he))

theorem outside_free (h : G.IsTree) (hd : D ⊆ G.edgeFinset)
    (hc : c ∈ blocks (G.deleteEdges ↑D)) : D \ frontier G c ⊆ outside G c := by
  intro e he
  obtain ⟨he,hn⟩ := mem_sdiff.mp he
  by_contra h'
  refine hn (mem_sdiff.mpr ⟨hd he,?_⟩)
  exact fun hy => (Finset.disjoint_left.mp (no_inner_cut h hc) he)
    ((mem_union.mp hy).resolve_right h')

theorem block_of_outer (hc : (G.induce (↑c : Set V)).Connected)
    (hd : D ⊆ outside G c) : c ∈ blocks (G.deleteEdges ↑(frontier G c ∪ D)) := by
  let H := G.deleteEdges ↑(frontier G c ∪ D)
  obtain ⟨u⟩ := hc.nonempty
  have inner_adj {v w : (↑c : Set V)} (ha : (G.induce (↑c : Set V)).Adj v w) :
      H.Adj v.val w.val := by
    have ha' : G.Adj v.val w.val := ha
    refine deleteEdges_adj.mpr ⟨ha',?_⟩
    intro he
    have hv : v.val ∈ c := v.property
    have hw : w.val ∈ c := w.property
    rcases mem_union.mp he with h | h
    · rcases (frontier_iff.mp h).2 with h | h
      · exact h.2 hw
      exact h.1 hv
    exact (outside_iff.mp (hd h)).2.1 hv
  let inc : G.induce (↑c : Set V) →g H := ⟨Subtype.val,fun h => inner_adj h⟩
  refine mem_blocks.mpr ⟨u.val,?_⟩
  ext v
  change v ∈ block H u.val ↔ v ∈ c
  rw [mem_block]
  constructor
  · intro hr
    rw [reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact u.property
    | @tail a b _ hab ih =>
      obtain ⟨ha,hn⟩ := deleteEdges_adj.mp hab
      by_contra h'
      exact hn (mem_union.mpr (.inl (frontier_iff.mpr ⟨ha,.inl ⟨ih,h'⟩⟩)))
  intro hv
  exact (hc.preconnected u ⟨v,hv⟩).map inc

theorem free_inverse (hd : D ⊆ outside G c) : (frontier G c ∪ D) \ frontier G c = D := by
  ext e
  rw [mem_sdiff,mem_union]
  have hh := fun (h : e ∈ D) (he : e ∈ frontier G c) =>
    Finset.disjoint_left.mp (frontier_disjoint G c) he (hd h)
  tauto

theorem fibre_weight (h : G.IsTree) (hc : (G.induce (↑c : Set V)).Connected) :
    (∑ D ∈ G.edgeFinset.powerset.filter (fun D : Finset (Sym2 V) =>
      c ∈ blocks (G.deleteEdges ↑D)), (2 : ℚ) ^ D.card) =
      2 ^ (frontier G c).card * 3 ^ (outside G c).card := by
  have hs : (3 : ℚ) ^ (outside G c).card =
      ∑ D ∈ (outside G c).powerset, (2 : ℚ) ^ D.card := by
    simpa [Finset.prod_const,show (1 : ℚ) + 2 = 3 by norm_num] using
      (Finset.prod_one_add (f := fun _ => (2 : ℚ)) (outside G c))
  rw [hs, Finset.mul_sum]
  symm
  refine Finset.sum_bij' (fun E _ => frontier G c ∪ E) (fun F _ => F \ frontier G c)
    ?_ ?_ ?_ ?_ ?_
  · intro E he
    have hs := mem_powerset.mp he
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,block_of_outer hc hs⟩
    intro e he
    exact (mem_union.mp he).elim (fun h => (mem_sdiff.mp h).1)
      (fun h => (mem_inter.mp (hs h)).1)
  · intro F hf
    obtain ⟨hf,hc'⟩ := mem_filter.mp hf
    exact mem_powerset.mpr (outside_free h (mem_powerset.mp hf) hc')
  · intro E he
    exact free_inverse (mem_powerset.mp he)
  · intro F hf
    exact union_sdiff_of_subset (frontier_forced (mem_filter.mp hf).2)
  intro E he
  have hd := (frontier_disjoint G c).mono_right (mem_powerset.mp he)
  rw [card_union_of_disjoint hd,pow_add]

end Subsets
end StanleyRed.Cards
