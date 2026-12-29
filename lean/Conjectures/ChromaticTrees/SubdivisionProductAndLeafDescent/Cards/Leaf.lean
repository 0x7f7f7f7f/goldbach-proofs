import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Cards.Swap
import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Reroot

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Cards
open RTree Polynomial
open scoped Classical

open SimpleGraph Cuts
variable {V W : Type} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- Delete the vertex itself, including its incident edge. -/
def leafCard (G : SimpleGraph V) (v : V) := graphA (G.induce ({v} : Set V)ᶜ)

theorem leaf_descriptor (h : G.IsTree) {v : V} (hv : ∃! w, G.Adj v w) :
    ∃ t : Multiset RTree, rooted h v = node {node t} ∧
      leafCard G v = Third.card (node t) ∧ cutU G = (node (node 0 ::ₘ t)).U := by
  have hk : (G.induce ({v} : Set V)ᶜ).IsTree :=
    ⟨h.connected.induce_compl_singleton_of_degree_eq_one
      (degree_eq_one_iff_existsUnique_adj.mpr hv), h.isAcyclic.induce _⟩
  obtain ⟨w,hw,hu⟩ := hv
  have hvc : v ∈ ({v} : Set V) := rfl
  have hwc : w ∈ ({v} : Set V)ᶜ := hw.ne'
  have one : Represents (G.induce ({v} : Set V)) ⟨v,hvc⟩ (node 0) :=
    isolated (fun a => Subtype.ext a.property)
  obtain ⟨M,hm,e,he⟩ := one
  obtain ⟨x,hx⟩ := from_graph (G.induce ({v} : Set V)ᶜ) ⟨w,hwc⟩ hk
  have c : leafCard G v = Third.card x := by
    rw [leafCard,graphA_rooted hk ⟨w,hwc⟩,rooted_eq hk hx]
  obtain ⟨N,hn,f,hf⟩ := hx
  have cross : ∀ a ∈ ({v} : Set V), ∀ b ∈ ({v} : Set V)ᶜ,
      (G.Adj a b ↔ a = v ∧ b = w) := by
    intro a ha b _
    change a = v at ha
    subst a
    exact ⟨fun hab => ⟨rfl, hu b hab⟩, fun hr => hr.2.symm ▸ hw⟩
  obtain ⟨i,hi⟩ := glue e f (congrArg Subtype.val he) (congrArg Subtype.val hf) cross
  have rep : Represents G v (node {x}) := ⟨_,.attach hm hn,i,hi⟩
  have eq : (node {x}).U = (node (node 0 ::ₘ x.children)).U := by
    simpa only [graftR,children_node,Multiset.cons_zero] using
      (ReRoot.move (node 0) x).equal_U
  exact ⟨x.children, by rw [node_children,rooted_eq h rep],
    by rw [node_children,c], rep.agrees.2.2.2.trans eq⟩

/-- A fixed pair of actual leaves. Equality of the two unlabelled deletion
polynomials exactly detects an isomorphism carrying one leaf to the other. -/
theorem specified_leaves_iff (h : G.IsTree) (k : H.IsTree) (u : cutU G = cutU H)
    {v : V} {w : W} (hv : ∃! r, G.Adj v r) (hw : ∃! s, H.Adj w s) :
    leafCard G v = leafCard H w ↔ ∃ e : G ≃g H, e v = w := by
  obtain ⟨i,hi,ci,ui⟩ := leaf_descriptor h hv
  obtain ⟨j,hj,cj,uj⟩ := leaf_descriptor k hw
  rw [ci,cj,Third.leaf_iff (ui.symm.trans (u.trans uj)),← rooted_iso_iff h k,hi,hj]
  constructor
  · rintro rfl
    rfl
  intro he
  have e : node i = node j := by simpa using congrArg children he
  simpa using congrArg children e

/-- The two graphs can be nontrivial and have different vertex types. -/
theorem leaf_card_iff (h : G.IsTree) (k : H.IsTree) (u : cutU G = cutU H)
    (n : 1 < Fintype.card V) :
    Nonempty (G ≃g H) ↔
      ∃ (v : V) (w : W), (∃! r, G.Adj v r) ∧ (∃! s, H.Adj w s) ∧
        graphA (G.induce ({v} : Set V)ᶜ) = graphA (H.induce ({w} : Set W)ᶜ) := by
  constructor
  · rintro ⟨e⟩
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp n
    obtain ⟨v,d⟩ := h.exists_vert_degree_one_of_nontrivial
    have hv := degree_eq_one_iff_existsUnique_adj.mp d
    have hw : ∃! s, H.Adj (e v) s := by
      obtain ⟨r,hr,hu⟩ := hv
      refine ⟨e r,e.map_adj_iff.mpr hr,?_⟩
      intro b hb
      obtain ⟨a,rfl⟩ := e.toEquiv.surjective b
      exact congrArg e (hu a (e.map_adj_iff.mp hb))
    exact ⟨v,e v,hv,hw,(specified_leaves_iff h k u hv hw).mpr ⟨e,rfl⟩⟩
  rintro ⟨v,w,hv,hw,c⟩
  obtain ⟨e,_⟩ := (specified_leaves_iff h k u hv hw).mp c
  exact ⟨e⟩

/-- Complete criterion, including the single-vertex tree and the necessity of
the original U equality. -/
theorem leaf_reconstruction_iff (h : G.IsTree) (k : H.IsTree) :
    Nonempty (G ≃g H) ↔ cutU G = cutU H ∧
      ((Fintype.card V = 1 ∧ Fintype.card W = 1) ∨
        ∃ (v : V) (w : W), (∃! r, G.Adj v r) ∧ (∃! s, H.Adj w s) ∧
          leafCard G v = leafCard H w) := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨v⟩ := h.connected.nonempty
    have u := iso_U e v
    refine ⟨u,?_⟩
    rcases lt_or_ge 1 (Fintype.card V) with n | n
    · exact .inr ((leaf_card_iff h k u n).mp ⟨e⟩)
    have he := n.antisymm (Fintype.card_pos_iff.mpr h.connected.nonempty)
    exact .inl ⟨he, (Fintype.card_congr e.toEquiv).symm.trans he⟩
  rintro ⟨u,⟨n,m⟩|⟨v,w,hv,hw,c⟩⟩
  · obtain ⟨r,hr⟩ := Fintype.card_eq_one_iff.mp n
    obtain ⟨s,hs⟩ := Fintype.card_eq_one_iff.mp m
    obtain ⟨e,_⟩ := (isolated (F:=G) hr).iso (isolated (F:=H) hs)
    exact ⟨e⟩
  obtain ⟨e,_⟩ := (specified_leaves_iff h k u hv hw).mp c
  exact ⟨e⟩

end StanleyRed.Cards
