import Conjectures.Cuts.Refute91d97b49daf27e1631af3bc3.Bisect

/-
SPDX-License-Identifier: Apache-2.0

Avoiding one graph. At irrational parameters there is just one
forbidden height at the given index. Two such heights are different.
If the observable blocks both inward moves, it must take values on
opposite sides of a gap. An intermediate value supplies a move.
-/

noncomputable section
namespace SplitGraph.Box
open Set Topology Filter PiNat
variable {d : Detector}

theorem trim (A : Box d) (n : ℕ) {z : ℝ} (hz : z ∈ Ioo A.l A.r)
    (s : Safe n A.a A.b z) : ∃ B : Box d, B.Refines A ∧ B.clear n := by
  have h : ∀ᶠ w in 𝓝 z, Safe n A.a A.b w :=
    (safe_open _ _ _).mem_nhds s
  obtain ⟨l,r,lr,f⟩ := interval ((inside hz).and h)
  have sub : Icc l r ⊆ A.base := fun _ e => (f _ e).1
  let B : Box d := ⟨l,r,lr,A.m,A.u,A.a,A.b,A.ab,A.L,A.H,A.lh,
    fun y hy => A.low y (sub hy), fun y hy => A.high y (sub hy)⟩
  exact ⟨B,⟨sub,Subset.rfl,le_rfl,fun _ _ => rfl,fun _ q h => (h q).elim⟩,
    fun _ e => (f _ e).2⟩

private theorem order_pair (A : Box d) (g : ℝ → K) (ok : ∀ z, Rel z (g z)) (n : ℕ) :
    ∃ x y, x ∈ Ioo A.l A.r ∧ y ∈ Ioo A.l A.r ∧
      Irrational x ∧ Irrational y ∧ cut n (g x) < cut n (g y) := by
  obtain ⟨x,ix,lx,xr⟩ := exists_irrational_btwn A.lr
  obtain ⟨y,iy,xy,yr⟩ := exists_irrational_btwn xr
  have ne : cut n (g x) ≠ cut n (g y) := by
    intro e
    have k := cut_inj n e
    exact xy.ne (rel_unique_z (ok x) (k.symm ▸ ok y))
  rcases lt_or_gt_of_ne ne with h | h
  · exact ⟨x,y,⟨lx,xr⟩,⟨lx.trans xy,yr⟩,ix,iy,h⟩
  · exact ⟨y,x,⟨lx.trans xy,yr⟩,⟨lx,xr⟩,iy,ix,h⟩

theorem skip (A : Box d) (n : ℕ) : ∃ B : Box d, B.Refines A ∧ B.clear n := by
  classical
  by_contra bad
  choose g ok using rel_ex
  have inBand (z : ℝ) (hz : z ∈ Ioo A.l A.r) (irr : Irrational z) :
      cut n (g z) ∈ A.band := by
    by_contra h
    apply bad
    apply A.trim n hz
    intro k rk
    rw [rel_uniq irr rk (ok z)]
    exact h
  obtain ⟨x,y,hx,hy,ix,iy,xy⟩ := A.order_pair g ok n
  obtain ⟨t,xt,ty⟩ := exists_rat_btwn xy
  have at' : (A.a : ℝ) < t := (inBand x hx ix).1.trans_lt xt
  have tb : (t : ℝ) < A.b := ty.trans_le (inBand y hy iy).2
  have below (z : ℝ) (hz : z ∈ Ioo A.l A.r) (irr : Irrational z)
      (sl : cut n (g z) < t) : A.H ≤ A.value t z := by
    apply le_of_not_gt
    intro h
    have s : Safe n t A.b z := by
      intro k rk v
      rw [rel_uniq irr rk (ok z)] at v
      exact sl.not_ge v.1
    have e : ∀ᶠ w in 𝓝 z, Safe n t A.b w := (safe_open _ _ _).mem_nhds s
    obtain ⟨B,r,a,b,c⟩ := A.move_left t at' tb hz h e
    exact bad ⟨B,r,fun w hw => by rw [a,b]; exact c w hw⟩
  have above (z : ℝ) (hz : z ∈ Ioo A.l A.r) (irr : Irrational z)
      (sl : (t : ℝ) < cut n (g z)) : A.value t z ≤ A.L := by
    apply le_of_not_gt
    intro h
    have s : Safe n A.a t z := by
      intro k rk v
      rw [rel_uniq irr rk (ok z)] at v
      exact sl.not_ge v.2
    have e : ∀ᶠ w in 𝓝 z, Safe n A.a t w := (safe_open _ _ _).mem_nhds s
    obtain ⟨B,r,a,b,c⟩ := A.move_right t at' tb hz h e
    exact bad ⟨B,r,fun w hw => by rw [a,b]; exact c w hw⟩
  obtain ⟨v,lv,vh⟩ := exists_between A.lh
  have hv : v ∈ Icc (A.value t y) (A.value t x) :=
    ⟨(above y hy iy ty).trans lv.le, vh.le.trans (below x hx ix xt)⟩
  obtain ⟨z,hz,ez⟩ := isPreconnected_Ioo.intermediate_value hy hx
    (A.value_cont t).continuousOn hv
  have h : (Ioo A.l A.r ∩ A.value t ⁻¹' Ioo A.L A.H).Nonempty :=
    ⟨z,hz,by change A.value t z ∈ Ioo A.L A.H; rw [ez]; exact ⟨lv,vh⟩⟩
  obtain ⟨w,iw,hw,lw,wh⟩ := dense_irrational.exists_mem_open
    (isOpen_Ioo.inter (isOpen_Ioo.preimage (A.value_cont t))) h
  rcases lt_or_gt_of_ne ((cut_irr n (g w)).ne_rat t) with u | u
  · exact wh.not_ge (below w hw iw u)
  · exact lw.not_ge (above w hw iw u)

end SplitGraph.Box
