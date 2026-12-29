import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Subdivision.Bridge

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Subdivision
open RTree
open scoped Classical

open Cuts SimpleGraph

variable {b m j : ℕ} {V W V' W' : Type} {F : SimpleGraph V} {G : SimpleGraph W}
  {J : SimpleGraph V'} {H : SimpleGraph W'}

namespace Routes

variable (p : Routes b F G)

/-- Every index of the path over e is an actual vertex slot.
Only the two boundary indices use original vertices. -/
def slot (e : G.edgeSet) (i : Fin (b+1)) : Slots b G :=
  if h : i.val=0 then .inl (p.src e)
  else if h' : i.val < b then .inr (e,⟨i.val-1,by omega⟩)
  else .inl (p.dst e)

theorem slot_point (e : G.edgeSet) (i : Fin (b+1)) :
    fill b G p.old p.point (p.slot e i) = p.point e i := by
  unfold slot
  split
  · rename_i h
    rw [h,p.start]
    rfl
  split
  · change p.point _ (i.val-1+1) = _
    rw [Nat.sub_add_cancel (by omega)]
  rw [show i.val=b by omega,p.finish]
  rfl

theorem path_injective (e : G.edgeSet) :
    Function.Injective (fun i : Fin (b+1) => p.point e i) := by
  have h : p.src e ≠ p.dst e := (G.mem_edgeSet.mp ((p.ends e).symm ▸ e.property)).ne
  have hs : p.dst e ≠ p.src e := Ne.symm h
  intro i j he
  have h' := p.slots.injective ((p.slot_point e i).trans
    (he.trans (p.slot_point e j).symm))
  apply Fin.ext
  unfold slot at h'
  split_ifs at h' <;> simp only [Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,Fin.mk.injEq] at h' <;> first | contradiction | omega

theorem segment (e : G.edgeSet) (i : ℕ) (hi : i < b) :
    F.Adj (p.point e i) (p.point e (i+1)) :=
  F.mem_edgeSet.mp ((p.edges _).mpr ⟨e,i,hi,rfl⟩)

end Routes

variable [Fintype V] [Fintype W] [Fintype V'] [Fintype W']

/-- The two numerical tests identify precisely the ordinary graph
construction with distinct new vertices and no extra edges. -/
theorem recognition_by_paths (hb : 2 ≤ b) (hm : 1 ≤ m) (ht : F.IsTree)
    (hn : Fintype.card V = b*(m-1)+1) :
    (∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W),
      G.IsTree ∧ Fintype.card W = m ∧ Nonempty (Routes b F G)) ↔
    Cb b (cutU F) = 2*(m-1) ∧ Pb b m (cutU F) = m := by
  rw [← recognition hb hm ht hn]
  constructor
  · rintro ⟨W,inst,G,hg,hc,hp⟩
    exact ⟨W,inst,G,hg,hc,(subdivision_iff_routes hb hg).mpr hp⟩
  rintro ⟨W,inst,G,hg,hc,hs⟩
  exact ⟨W,inst,G,hg,hc,hs.paths hb⟩

theorem Routes.inverse (p : Routes b F G) (hb : 2 ≤ b) (hg : G.IsTree)
    {l : Bag} (hj : 0 < j) (hl : j ∈ l) :
    coefficient (cutU G) l = coefficient (cutU F) (stamp b j l) / l.count j :=
  ((subdivision_iff_routes hb hg).mpr ⟨p⟩).inverse hb hj hl

theorem Routes.iso_iff (p : Routes b F G) (q : Routes b J H)
    (hb : 2 ≤ b) (hg : G.IsTree) (hh : H.IsTree) :
    Nonempty (F ≃g J) ↔ Nonempty (G ≃g H) :=
  ((subdivision_iff_routes hb hg).mpr ⟨p⟩).iso_iff ((subdivision_iff_routes hb hh).mpr ⟨q⟩) hb

theorem Routes.strict_descent (p : Routes b F G) (hb : 2 ≤ b) (hg : G.IsTree)
    (hm : 2 ≤ Fintype.card W) (bad : BadPair F J) :
    Fintype.card W < Fintype.card V ∧
    ∃ (W' : Type) (_ : Fintype W') (H : SimpleGraph W'),
      Fintype.card W' = Fintype.card W ∧ Nonempty (Routes b J H) ∧ BadPair G H := by
  obtain ⟨h,W',inst,H,hw,hs,bad'⟩ :=
    Subdivision.strict_descent bad ((subdivision_iff_routes hb hg).mpr ⟨p⟩) hb hm
  exact ⟨h,W',inst,H,hw,hs.paths hb,bad'⟩

theorem minimal_no_paths (bad : Minimal F J) (hb : 2 ≤ b) (hg : G.IsTree)
    (hm : 2 ≤ Fintype.card W) : ¬ Nonempty (Routes b F G) := by
  intro h
  exact minimal_exclusion bad hb hm ⟨W,_,G,hg,rfl,(subdivision_iff_routes hb hg).mpr h⟩

end StanleyRed.Subdivision
