import Conjectures.Cuts.Refutededa36a62f2c235ebdaa4937.Sensors

/-
SPDX-License-Identifier: Apache-2.0
Compactness reduces a uniform approximation to a finite collection of
bands. The inner sets still cover when both ends of each band are varied.
-/

namespace SepDims359.Band
open Set Topology Ishiki.M1M3.CompactOpenPairTests

variable {D : Coloring}

private theorem on_maps (x : D.space) {V : Set MapR} (vo : IsOpen V) (xv : x.val.2 ∈ V) :
    ∃ J : Finset (Band D), x ∈ core J ∧ ∀ y ∈ hull J, y.val.2 ∈ V := by
  classical
  let f := x.val.2
  obtain ⟨⟨K,n⟩,⟨ck,_⟩,sub⟩ := (neighborhood_basis f).mem_iff.mp (vo.mem_nhds xv)
  let r := (1/2 : ℝ)^n
  have rp : 0 < r := by dsimp [r]; positivity
  let U (t : ℝ) := f ⁻¹' Ioo (t - r/5) (t + r/5)
  let A (t : ℝ) := K ∩ f ⁻¹' Icc (t - r/5) (t + r/5)
  have ck' (t) : IsCompact (A t) := ck.inter_right (isClosed_Icc.preimage f.continuous)
  let B (t : ℝ) : Band D :=
    ⟨window D (A t) (ck' t),t - 3*r/5,t - 2*r/5,t + 2*r/5,t + 3*r/5,
      by linarith,by linarith⟩
  have cov : K ⊆ ⋃ t, U t := by
    intro p _
    exact mem_iUnion.mpr ⟨f p,show f p ∈ Ioo (f p - r/5) (f p + r/5) from
      ⟨by linarith,by linarith⟩⟩
  obtain ⟨s,sc⟩ := ck.elim_finite_subcover U
    (fun _ => isOpen_Ioo.preimage f.continuous) cov
  refine ⟨s.image B,mem_iInter₂.mpr ?_,?_⟩
  · intro b hb
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hb
    change f '' A t ⊆ Ioo (t - 2*r/5) (t + 2*r/5)
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨h,k⟩ : t - r/5 ≤ f p ∧ f p ≤ t + r/5 := hp.2
    exact ⟨by linarith,by linarith⟩
  · intro y hy
    apply sub
    intro p hp
    obtain ⟨t,ts,pt⟩ := mem_iUnion₂.mp (sc hp)
    have hi : f p ∈ Ioo (t - r/5) (t + r/5) := pt
    have pa : p ∈ A t := ⟨hp,Ioo_subset_Icc_self hi⟩
    have sy : y.val.2 '' A t ⊆ Ioo (t - 3*r/5) (t + 3*r/5) :=
      mem_iInter₂.mp hy (B t) (Finset.mem_image_of_mem _ ts)
    obtain ⟨l,u⟩ := sy (mem_image_of_mem _ pa)
    change dist (y.val.2 p) (f p) < r
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [hi.1,hi.2]

theorem basis (x : D.space) {U : Set D.space} (uo : IsOpen U) (xu : x ∈ U) :
    ∃ J : Finset (Band D), x ∈ core J ∧ hull J ⊆ U := by
  classical
  obtain ⟨W,wo,rfl⟩ := isOpen_induced_iff.mp uo
  obtain ⟨A,V,ao,vo,xa,xv,av⟩ := isOpen_prod_iff.mp wo x.val.1 x.val.2 xu
  obtain ⟨a,d,⟨al,du⟩,ad⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ao.mem_nhds xa)
  obtain ⟨b,ab,bl⟩ := exists_between al
  obtain ⟨c,cu,cd⟩ := exists_between du
  obtain ⟨J,xj,sj⟩ := on_maps x vo xv
  let B : Band D := ⟨clock D,a,b,c,d,ab,cd⟩
  refine ⟨insert B J,mem_iInter₂.mpr ?_,?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | h
    · exact singleton_subset_iff.mpr (show x.val.1 ∈ Ioo b c from ⟨bl,cu⟩)
    · exact mem_iInter₂.mp xj i h
  · intro y hy
    have h1 : {y.val.1} ⊆ Ioo a d := mem_iInter₂.mp hy B (Finset.mem_insert_self ..)
    have h2 : y ∈ hull J := mem_iInter₂.mpr fun j hj =>
      mem_iInter₂.mp hy j (Finset.mem_insert_of_mem hj)
    exact av ⟨ad (singleton_subset_iff.mp h1),sj y h2⟩

end SepDims359.Band
