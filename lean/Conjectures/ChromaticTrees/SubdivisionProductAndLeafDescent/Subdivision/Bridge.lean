import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Subdivision.Connect

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Subdivision
open RTree
open scoped Classical

open Cuts SimpleGraph

variable {V W : Type} [Fintype V] [Fintype W] {F : SimpleGraph V} {G : SimpleGraph W}
  {b k : ℕ} {A M : Model} {x : RTree}

namespace Layout

theorem routes (a : Layout k M A) (hk : 2 ≤ k+1)
    (hm : Realizes M x) (ha : Realizes A (stretch (k+1) x))
    (f : whole M ≃g G) (u : whole A ≃g F) :
    Nonempty (Routes (k+1) F G) := by
  let η : M.E ≃ G.edgeSet := (Equiv.ofBijective (edgeIndex M) hm.bijective).trans f.mapEdgeSet
  let source : G.edgeSet → W := fun e => f (M.src (η.symm e))
  let target : G.edgeSet → W := fun e => f (M.dst (η.symm e))
  let old : W → V := fun v => u (a.old (f.symm v))
  let point : G.edgeSet → ℕ → V := fun e i => u (a.point (η.symm e) i)
  refine ⟨⟨old,point,source,target,?_,?_,?_,?_,?_⟩⟩
  · intro e
    obtain ⟨e,rfl⟩ := η.surjective e
    simp only [source,target,Equiv.symm_apply_apply]
    rfl
  · intro e
    change u (a.point _ 0) = u (a.old (f.toEquiv.symm (f.toEquiv _)))
    rw [Equiv.symm_apply_apply,a.start]
  · intro e
    change u (a.point _ (k+1)) = u (a.old (f.toEquiv.symm (f.toEquiv _)))
    rw [Equiv.symm_apply_apply,a.finish]
  · apply (Fintype.bijective_iff_surjective_and_card _).mpr
    constructor
    · intro v
      obtain ⟨w,rfl⟩ := u.surjective v
      rcases a.onto w with ⟨w,rfl⟩|⟨e,i,hp,hi,rfl⟩
      · refine ⟨.inl (f w),?_⟩
        change u (a.old (f.toEquiv.symm (f.toEquiv w))) = _
        rw [Equiv.symm_apply_apply]
      refine ⟨.inr (η e,⟨i-1,by omega⟩),?_⟩
      change u (a.point (η.symm (η e)) (i-1+1)) = _
      rw [Equiv.symm_apply_apply,Nat.sub_add_cancel hp]
    unfold Slots
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
      ← Fintype.card_congr f.toEquiv,← Fintype.card_congr η,← Fintype.card_congr u.toEquiv,
      hm.sizes.1,ha.sizes.1,stretch_order hk,← hm.sizes.2]
    simp only [Nat.add_sub_cancel]
    ring
  intro s
  constructor
  · intro hs
    let ξ : A.E ≃ F.edgeSet :=
      (Equiv.ofBijective (edgeIndex A) ha.bijective).trans u.mapEdgeSet
    obtain ⟨j,hj⟩ := ξ.surjective ⟨s,hs⟩
    have he : Sym2.map u (Cuts.edge A j) = s := congrArg Subtype.val hj
    obtain ⟨e,i,hi,he'⟩ := a.exhaust j
    refine ⟨η e,i,hi,?_⟩
    simp only [point,Equiv.symm_apply_apply]
    exact he.symm.trans (congrArg (Sym2.map u) he')
  rintro ⟨e,i,hi,rfl⟩
  obtain ⟨j,hj⟩ := a.advance (η.symm e) i hi
  have h : Sym2.map u (Cuts.edge A j) ∈ F.edgeSet :=
    u.map_mem_edgeSet_iff.mpr (edgeIndex A j).property
  rw [hj] at h
  exact h

end Layout

theorem paths_of_representations {w : W} {v : V} (hb : 2 ≤ b)
    (hg : Represents G w x) (hf : Represents F v (stretch b x)) :
    Nonempty (Routes b F G) := by
  cases b with
  | zero => omega
  | succ k =>
    obtain ⟨M,hm,f,_⟩ := hg
    obtain ⟨A,ha,⟨a⟩⟩ := Layout.realize hm k
    have hr : Represents (whole A) A.root (stretch (k+1) x) := ⟨A,ha,Iso.refl,rfl⟩
    obtain ⟨u,_⟩ := hr.iso hf
    exact a.routes hb hm ha f u

theorem IsSubdivision.paths (h : IsSubdivision b F G) (hb : 2 ≤ b) :
    Nonempty (Routes b F G) := by
  obtain ⟨v,w,x,hg,hf⟩ := h
  exact paths_of_representations hb hg hf

/-- Equivalence with the vertex-and-edge definition, whose target is not
assumed in advance to be a tree. -/
theorem subdivision_iff_routes (hb : 2 ≤ b) (hg : G.IsTree) :
    IsSubdivision b F G ↔ Nonempty (Routes b F G) := by
  refine ⟨fun h => h.paths hb,?_⟩
  rintro ⟨p⟩
  obtain ⟨w⟩ := hg.connected.nonempty
  obtain ⟨x,hx⟩ := from_graph G w hg
  obtain ⟨A,ha⟩ := exists_model (stretch b x)
  have hr : Represents (whole A) A.root (stretch b x) := ⟨A,ha,Iso.refl,rfl⟩
  obtain ⟨q⟩ := paths_of_representations hb hx hr
  exact ⟨_,w,x,hx,hr.transport (q.graphIso p)⟩

theorem exists_routes (hb : 2 ≤ b) (hg : G.IsTree) :
    ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V), F.IsTree ∧ Nonempty (Routes b F G) := by
  obtain ⟨w⟩ := hg.connected.nonempty
  obtain ⟨x,hx⟩ := from_graph G w hg
  obtain ⟨A,ha⟩ := exists_model (stretch b x)
  have hr : Represents (whole A) A.root (stretch b x) := ⟨A,ha,Iso.refl,rfl⟩
  exact ⟨A.V,A.fv,whole A,ha.tree,paths_of_representations hb hx hr⟩

end StanleyRed.Subdivision
