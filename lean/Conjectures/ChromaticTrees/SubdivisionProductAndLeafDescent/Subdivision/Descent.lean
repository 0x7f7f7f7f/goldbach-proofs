import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Counterexample
import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Subdivision.Inverse
import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Subdivision.Recognition

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Subdivision
open RTree
open scoped Classical

open Cuts SimpleGraph

theorem all_ones (x : RTree) :
    coefficient x.U (Multiset.replicate x.order 1) = 1 := by
  obtain ⟨k,hk,ht,_⟩ := stretch_tiling (b:=2) (by decide) x
  let s := Multiset.replicate x.order 1
  have hs : 1 ∈ s := Multiset.mem_replicate.mpr ⟨x.order_pos.ne',rfl⟩
  have e := inverse_count (b:=2) (by decide) (by decide) hs x
  have he : stamp 2 1 s = target 2 k := by
    simp only [s,hk,stamp,Multiset.replicate_succ,Multiset.erase_cons_head,
      special,scale,Multiset.map_replicate,target]
  have hc : s.count 1 = k+1 := by simp [s,hk]
  have hp := ht.exact_P (by decide)
  rw [he,hc] at e
  unfold P at hp
  have h : (profile x).count s = 1 := by
    apply Nat.mul_left_cancel (show 0 < k+1 by omega)
    rw [← e,hp,mul_one,add_comm]
  rw [coefficient_U,h,Nat.cast_one]

variable {V W V' W' : Type} [Fintype V] [Fintype W] [Fintype V'] [Fintype W']
  {F : SimpleGraph V} {G : SimpleGraph W} {J : SimpleGraph V'} {H : SimpleGraph W'}
  {b m j : ℕ} {l : Bag}

theorem IsSubdivision.size (h : IsSubdivision b F G) (hb : 2 ≤ b) :
    Fintype.card V = b*(Fintype.card W-1)+1 := by
  obtain ⟨_,_,x,hg,hf⟩ := h
  rw [hg.agrees.2.1,hf.agrees.2.1,stretch_order hb]

/-- The graph coefficient of the original is recovered by removing exactly one
copy of j and dividing by its multiplicity. -/
theorem IsSubdivision.inverse (h : IsSubdivision b F G) (hb : 2 ≤ b)
    (hj : 0 < j) (hl : j ∈ l) :
    coefficient (cutU G) l = coefficient (cutU F) (stamp b j l) / l.count j := by
  obtain ⟨_,_,x,hg,hf⟩ := h
  rw [hg.agrees.2.2.2,hf.agrees.2.2.2]
  exact inverse_coeff hb hj hl x

omit [Fintype V] in
theorem IsSubdivision.all_ones (h : IsSubdivision b F G) :
    coefficient (cutU G) (Multiset.replicate (Fintype.card W) 1) = 1 := by
  obtain ⟨_,_,x,hg,_⟩ := h
  rw [hg.agrees.2.2.2,hg.agrees.2.1]
  exact Subdivision.all_ones x

theorem IsSubdivision.descend_U (h : IsSubdivision b F G) (h' : IsSubdivision b J H)
    (hb : 2 ≤ b) (he : cutU F = cutU J) : cutU G = cutU H := by
  obtain ⟨_,_,x,hg,hf⟩ := h
  obtain ⟨_,_,y,hh,hj⟩ := h'
  rw [hf.agrees.2.2.2,hj.agrees.2.2.2] at he
  rw [hg.agrees.2.2.2,hh.agrees.2.2.2]
  exact descend hb he

omit [Fintype V] [Fintype W] in
theorem IsSubdivision.iso (h : IsSubdivision b F G) (h' : IsSubdivision b J H)
    (hi : Nonempty (G ≃g H)) : Nonempty (F ≃g J) := by
  obtain ⟨_,_,x,hg,hf⟩ := h
  obtain ⟨_,_,y,hh,hj⟩ := h'
  exact (iso_iff_reroot hf hj).mpr (stretch_reroot b ((iso_iff_reroot hg hh).mp hi))

theorem strict_descent (p : BadPair F J) (h : IsSubdivision b F G)
    (hb : 2 ≤ b) (hm : 2 ≤ Fintype.card W) :
    Fintype.card W < Fintype.card V ∧
    ∃ (W' : Type) (_ : Fintype W') (H : SimpleGraph W'),
      Fintype.card W' = Fintype.card W ∧ IsSubdivision b J H ∧ BadPair G H := by
  obtain ⟨hf,hj,he,hn⟩ := p
  have hg : G.IsTree := by
    obtain ⟨_,_,x,hg,_⟩ := h
    exact hg.agrees.1
  have hs := h.size hb
  have e := equal_order hf hj he
  have ht := (recognition hb (by omega : 1 ≤ Fintype.card W) hf hs).mp ⟨W,_,G,hg,rfl,h⟩
  rw [he] at ht
  obtain ⟨W',inst,H,hh,hw,h'⟩ := (recognition hb (by omega : 1 ≤ Fintype.card W) hj (e.symm.trans hs)).mpr ht
  have hl := Nat.mul_le_mul_right (Fintype.card W-1) hb
  exact ⟨by omega,W',inst,H,hw,h',hg,hh,h.descend_U h' hb he,mt (h.iso h') hn⟩

theorem minimal_exclusion (p : Minimal F J) (hb : 2 ≤ b) (hm : 2 ≤ m) :
    ¬ HasSource b m F := by
  rintro ⟨W,inst,G,_,hw,h⟩
  obtain ⟨hlt,W',inst',H,_,_,bad⟩ := strict_descent p.1 h hb (by omega)
  exact hlt.not_ge (p.2 bad)

end StanleyRed.Subdivision
