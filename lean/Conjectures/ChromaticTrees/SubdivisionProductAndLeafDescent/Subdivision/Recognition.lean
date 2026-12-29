import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Subdivision.Rigid

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Subdivision
open RTree
open scoped Classical

open Cuts SimpleGraph

/-- Decode the partition multiset from the bare polynomial, without any root. -/
def decode (u : R) : Multiset Bag :=
  u.support.val.bind fun d => Multiset.replicate (u.coeff d).num.toNat d.toMultiset

theorem decode_U (x : RTree) : decode x.U = profile x := by
  refine Multiset.ext.mpr fun l => ?_
  rw [decode,Multiset.count_bind,Multiset.sum_map_eq_nsmul_single l.toFinsupp]
  · have e : x.U.coeff l.toFinsupp = (profile x).count l := coefficient_U x l
    by_cases h : l.toFinsupp ∈ x.U.support.val
    · rw [Multiset.count_eq_one_of_mem x.U.support.nodup h,one_smul,
        Multiset.toFinsupp_toMultiset,Multiset.count_replicate_self,e]
      simp
    rw [Multiset.count_eq_zero_of_notMem h,zero_smul]
    rw [Finset.mem_val,MvPolynomial.mem_support_iff,e] at h
    simp_all
  intro d hd _
  rw [Multiset.count_replicate,ite_eq_right (mt Finsupp.toMultiset_eq_iff.mp hd)]

def Cb (b : ℕ) (u : R) := C b (decode u)
def Pb (b m : ℕ) (u : R) := coefficient u (target b (m-1))

variable {b k m : ℕ} {x : RTree}

theorem residue (hb : 2 ≤ b) (hn : x.order = b*k+1) : x.order % b = 1 := by
  rw [hn,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]

theorem recognize (hb : 2 ≤ b) (hn : x.order = b*k+1) :
    (∃ z, z.order = k+1 ∧ ReRoot x (stretch b z)) ↔
      C b (profile x) = 2*k ∧ P b k (profile x) = k+1 := by
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨l,he,t,e⟩ := stretch_tiling hb z
    have hl : l=k := by omega
    subst l
    rw [profile_iff.mpr h.equal_U,C_eq_score hb (residue hb t.size),e,t.exact_P hb]
    omega
  rintro ⟨hc,hp⟩
  obtain ⟨y,q,hy,t⟩ := tiling_of_positive hb hn (by omega)
  rw [profile_iff.mpr hy.equal_U,C_eq_score hb (residue hb t.size)] at hc
  rw [profile_iff.mpr hy.equal_U,t.exact_P hb] at hp
  obtain ⟨z,hz,rfl⟩ := t.rigid hb (by simpa [fee] using hc) (by omega)
  exact ⟨z,hz,hy⟩

/-- A graph obtained by replacing each original edge by a b-edge path.
The source and target may have unrelated vertex types. -/
def IsSubdivision {V W : Type} (b : ℕ) (F : SimpleGraph V) (G : SimpleGraph W) : Prop :=
  ∃ (v : V) (w : W) (x : RTree), Represents G w x ∧ Represents F v (stretch b x)

def HasSource {V : Type} (b m : ℕ) (F : SimpleGraph V) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W),
    G.IsTree ∧ Fintype.card W = m ∧ IsSubdivision b F G

variable {V W : Type} [Fintype V] [Fintype W] {F : SimpleGraph V} {G : SimpleGraph W}

theorem source_iff {v : V} (h : Represents F v x) : HasSource b m F ↔
    ∃ z, z.order = m ∧ ReRoot x (stretch b z) := by
  constructor
  · rintro ⟨W,inst,G,_,hw,v',w,z,hg,hf⟩
    exact ⟨z,hg.agrees.2.1.symm.trans hw,h.reroot hf⟩
  rintro ⟨z,hz,hr⟩
  obtain ⟨w,hw⟩ := h.changeRoot hr
  obtain ⟨J,hj⟩ := exists_model z
  exact ⟨J.V,J.fv,whole J,hj.tree,hj.sizes.1.trans hz,w,J.root,z,
    ⟨J,hj,Iso.refl,rfl⟩,hw⟩

theorem recognition (hb : 2 ≤ b) (hm : 1 ≤ m) (ht : F.IsTree)
    (hn : Fintype.card V = b*(m-1)+1) :
    HasSource b m F ↔ Cb b (cutU F) = 2*(m-1) ∧ Pb b m (cutU F) = m := by
  obtain ⟨v⟩ := ht.connected.nonempty
  obtain ⟨x,hx⟩ := from_graph F v ht
  have h := recognize hb (hx.agrees.2.1.symm.trans hn)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h
  rw [source_iff hx,hx.agrees.2.2.2,Cb,Pb,decode_U,coefficient_U, Nat.cast_inj]
  exact h

end StanleyRed.Subdivision
