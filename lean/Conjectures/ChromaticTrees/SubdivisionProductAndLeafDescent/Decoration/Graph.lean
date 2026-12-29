import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Decoration.Recognize
import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Decoration.Contract
import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.ProductGraph

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

/-! The fixed-block equivalence and the candidate-free recognition test on
finite simple graphs. Both use literal graph products, not abstract labels. -/
noncomputable section
namespace StanleyRed.ProductGraph
open SimpleGraph Cuts RTree Decoration Polynomial
open scoped Classical

variable {V W V' W' : Type} [Fintype V] [Fintype W] [Fintype V'] [Fintype W']
  {T : SimpleGraph V} {K : SimpleGraph W} {J : SimpleGraph V'} {K' : SimpleGraph W'}
  {r : W} {r' : W'} {N b : ℕ}

def blockAlgebra (K : SimpleGraph W) (r : W) : Subalgebra ℚ R :=
  Algebra.adjoin ℚ (Set.range fun i : ℕ => closeP (rootL K r ^ (i+1)))

theorem blockAlgebra_eq {B : RTree} (hB : Represents K r B) :
    blockAlgebra K r = AlgebraOf B := by
  rw [blockAlgebra,rootL_eq hB]
  rfl

/-- Isomorphism to a rooted product over a genuine N-vertex tree. -/
def HasProduct (T : SimpleGraph V) (K : SimpleGraph W) (r : W) (N : ℕ) :=
  ∃ G : SimpleGraph (Fin N), G.IsTree ∧ Nonempty (T ≃g product G K r)

theorem finite_rep {x : RTree} (hx : x.order = N) :
    ∃ G : SimpleGraph (Fin N), ∃ v, Represents G v x := by
  obtain ⟨A,h⟩ := exists_model x
  let e := Fintype.equivFinOfCardEq (h.sizes.1.trans hx)
  exact ⟨_,_,A,h,Iso.map e _,rfl⟩

theorem HasProduct.mem (ht : T.IsTree) (hk : K.IsTree) (h : HasProduct T K r N) :
    cutU T ∈ blockAlgebra K r := by
  obtain ⟨G,hg,⟨e⟩⟩ := h
  obtain ⟨w⟩ := ht.connected.nonempty
  obtain ⟨v⟩ := hg.connected.nonempty
  obtain ⟨x,hx⟩ := from_graph G v hg
  obtain ⟨B,hB⟩ := from_graph K r hk
  rw [iso_U e w,(represents hx hB).agrees.2.2.2,blockAlgebra_eq hB]
  exact decorate_mem B x

theorem self_certify (ht : T.IsTree) (hk : K.IsTree) (r : W) (hN : 2 ≤ N)
    (hn : Fintype.card V = Fintype.card W * N) :
    cutU T ∈ blockAlgebra K r ↔ HasProduct T K r N := by
  refine ⟨?_,HasProduct.mem ht hk⟩
  obtain ⟨w⟩ := ht.connected.nonempty
  obtain ⟨x,hx⟩ := from_graph T w ht
  obtain ⟨B,hB⟩ := from_graph K r hk
  rw [hx.agrees.2.1,hB.agrees.2.1] at hn
  rw [hx.agrees.2.2.2,blockAlgebra_eq hB,member_iff hN hn]
  rintro ⟨H,h,he⟩
  obtain ⟨G,v,hg⟩ := finite_rep h
  exact ⟨G,hg.agrees.1,(iso_iff_reroot hx (represents hg hB)).mpr he⟩

theorem candidate_eq_root (ht : T.IsTree) (hk : K.IsTree) (hN : 2 ≤ N)
    (hn : Fintype.card V = Fintype.card W * N) (hm : cutU T ∈ blockAlgebra K r) :
    RootTest.candidate (Fintype.card V) (Fintype.card W) N (cutU T) = rootL K r := by
  obtain ⟨w⟩ := ht.connected.nonempty
  obtain ⟨x,hx⟩ := from_graph T w ht
  obtain ⟨B,hB⟩ := from_graph K r hk
  rw [hx.agrees.2.1,hB.agrees.2.1] at hn
  rw [hx.agrees.2.2.2,blockAlgebra_eq hB] at hm
  rw [hx.agrees.2.1,hB.agrees.2.1,hx.agrees.2.2.2,rootL_eq hB]
  exact candidate_of_member hN hn hm

theorem unique_root (ht : T.IsTree) (hj : J.IsTree) (hk : K.IsTree) (hk' : K'.IsTree)
    (hN : 2 ≤ N) (hn : Fintype.card V = Fintype.card W * N)
    (hn' : Fintype.card V' = Fintype.card W' * N) (hb : Fintype.card W = Fintype.card W')
    (he : cutU T = cutU J) (hm : cutU T ∈ blockAlgebra K r)
    (hm' : cutU J ∈ blockAlgebra K' r') : ∃ e : K ≃g K', e r = r' := by
  obtain ⟨B,hB⟩ := from_graph K r hk
  obtain ⟨B',hB'⟩ := from_graph K' r' hk'
  have hl : B.L = B'.L := by
    rw [← rootL_eq hB,← rootL_eq hB',← candidate_eq_root ht hk hN hn hm,
      ← candidate_eq_root hj hk' hN hn' hm',hn,hn',hb,he]
  cases RootTest.L_injective hl
  exact hB.iso hB'

/-- No choice of a decoration appears on the input side. -/
theorem test_iff (ht : T.IsTree) (hN : 2 ≤ N) (hn : Fintype.card V = b * N) :
    RootTest.Test (Fintype.card V) b N (cutU T) ↔
      ∃ K : SimpleGraph (Fin b), K.IsTree ∧ ∃ r, HasProduct T K r N := by
  obtain ⟨w⟩ := ht.connected.nonempty
  obtain ⟨x,hx⟩ := from_graph T w ht
  constructor
  · rw [hx.agrees.2.1,hx.agrees.2.2.2]
    intro h
    obtain ⟨B,hb,_,hm⟩ := RootTest.sound h
    obtain ⟨K,r,hK⟩ := finite_rep hb
    refine ⟨K,hK.agrees.1,r,(self_certify ht hK.agrees.1 r hN (by simpa using hn)).mp ?_⟩
    rwa [blockAlgebra_eq hK,hx.agrees.2.2.2]
  rintro ⟨K,hK,r,h⟩
  obtain ⟨B,hB⟩ := from_graph K r hK
  have hn' : Fintype.card V = Fintype.card (Fin b) * N := by simpa using hn
  have hm := h.mem ht hK
  rw [hx.agrees.2.1,hB.agrees.2.1] at hn'
  rw [hx.agrees.2.2.2,blockAlgebra_eq hB] at hm
  have hb : b = B.order := (Fintype.card_fin b).symm.trans hB.agrees.2.1
  rw [hx.agrees.2.1,hx.agrees.2.2.2,hb]
  exact RootTest.complete (by omega) rfl (high_of_member hN hn' hm) hm

theorem root_unique_trunc (ht : T.IsTree) (hb : 0 < b) (hN : 0 < N) :
    ∃! f : R[X], f.natDegree < b ∧ f.coeff 0 = 1 ∧
      X ^ b ∣ f ^ N - RootTest.highRow (Fintype.card V) b (cutU T) := by
  obtain ⟨w⟩ := ht.connected.nonempty
  obtain ⟨x,hx⟩ := from_graph T w ht
  rw [hx.agrees.2.1,hx.agrees.2.2.2]
  exact RootTest.highRow_unique x hb hN

theorem iso_descends (ht : T.IsTree) (hj : J.IsTree) (hk : K.IsTree) (hk' : K'.IsTree)
    (hb : Fintype.card W = Fintype.card W')
    (e : Nonempty (product T K r ≃g product J K' r')) : Nonempty (T ≃g J) := by
  obtain ⟨v⟩ := ht.connected.nonempty
  obtain ⟨u⟩ := hj.connected.nonempty
  obtain ⟨x,hx⟩ := from_graph T v ht
  obtain ⟨y,hy⟩ := from_graph J u hj
  obtain ⟨B,hB⟩ := from_graph K r hk
  obtain ⟨B',hB'⟩ := from_graph K' r' hk'
  rw [hB.agrees.2.1,hB'.agrees.2.1] at hb
  exact (iso_iff_reroot hx hy).mpr (reflect_iso hb
    ((iso_iff_reroot (represents hx hB) (represents hy hB')).mp e))

theorem iso_iff (ht : T.IsTree) (hj : J.IsTree) (hk : K.IsTree) (r : W) :
    Nonempty (product T K r ≃g product J K r) ↔ Nonempty (T ≃g J) :=
  ⟨iso_descends ht hj hk hk rfl,fun h => liftIso_nonempty h K r⟩

end StanleyRed.ProductGraph
