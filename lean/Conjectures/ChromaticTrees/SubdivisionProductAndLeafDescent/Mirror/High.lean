import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Mirror.Path

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Mirror
open Polynomial RTree

open MvPolynomial (pderiv)
variable {i j n m u v : ℕ} {F G : R[X]} {A D B : RTree} {a : R} {K : List RTree}

theorem separate_high (hf : Good i i n F) (hg : Good i i m G)
    (hl : n + mass K < i) (hr : m + mass K < i) : pderiv i (separate K F G) = 0 := by
  induction K generalizing n F with
  | nil =>
    rw [separate,Derivation.leibniz,hg.left_zero (by omega),hf.left_zero (by omega)]
    simp
  | cons V K ih =>
    have hq := (hg.mul (good_right (V::K))).left_zero hr
    rw [mass] at hl hr
    rw [separate,map_add,Derivation.leibniz,hq,hf.left_zero (by omega),
      ih (hf.mul (Good.L V)) (by omega) (by omega)]
    simp

theorem high_marker (ha : A.order = B.order) (hd : D.order = B.order)
    (hi : B.order + mass K < i) :
    pderiv i (discrepancy K A D B) =
      (chi A D B * intact K).coeff i + (chi A D B * intact K).coeff i := by
  have hh (T : RTree) (ht : T.order = B.order) : dcoeff i T.L = 0 :=
    dcoeff_L_high T (fun _ hy => (child_lt hy).trans (by omega))
  have hm : dcoeff i (intact K) = 0 :=
    (good_intact K (j:=i)).fst.vanish (by omega)
  have hv : dcoeff i (chi A D B * intact K) = 0 := by
    unfold chi
    rw [dcoeff_mul,map_sub,dcoeff_mul,dcoeff_mul,hh A ha,hh D hd,hh B rfl,hm]
    simp
  have hl (T U : RTree) (ht : T.order = B.order) (hu : U.order = B.order) :
      pderiv i (separate K T.L U.L) = 0 :=
    separate_high (Good.L T) (Good.L U) (by omega) (by omega)
  rw [discrepancy_eq]
  simp only [splitDiff,mul_one,map_add,map_sub,pderiv_closeP,hv,map_zero,add_zero,
    hl A D ha hd,hl D A hd ha,hl B B rfl rfl,sub_self]

theorem degree_chi (ha : A.order = B.order) (hd : D.order = B.order)
    (he : discrepancy K A D B = 0) : (chi A D B).natDegree ≤ B.order := by
  by_contra! h
  have hh := high_marker ha hd (K:=K) (Nat.add_lt_add_right h (mass K))
  rw [he,map_zero,coeff_mul_add_eq_of_natDegree_le le_rfl (intact_top K).bound,
    (intact_top K).peak,mul_one,← two_mul] at hh
  have hz : chi A D B ≠ 0 := by
    intro hz
    rw [hz,natDegree_zero] at h
    omega
  exact (mul_ne_zero two_ne_zero (top_ne hz)) hh.symm

theorem Small.deriv (h : Small A D B u) (hi : u ≤ i) : dcoeff i (chi A D B) = 0 := by
  rw [chi,map_sub,dcoeff_mul,dcoeff_mul,(h.1.mono hi).deriv,
    (h.2.1.mono hi).deriv,(h.2.2.mono hi).deriv]
  simp

/-- In the connected term the two derivatives cannot both be paid for by
the kernel. Nor can one be paid for by the kernel and the other by the
degree-bounded root factor. -/
theorem only_separate (h : Peak A D B u v a) (hs : Small A D B u)
    (he : discrepancy K A D B = 0) :
    pderiv (u + mass K) (pderiv u (splitDiff K 1 A D B)) = 0 := by
  have hf : Good u (u + mass K) B.order (chi A D B) :=
    Good.nolabel (degree_chi h.ha h.hd he) (hs.deriv le_rfl) (hs.deriv (Nat.le_add_right _ _))
  have hz := (hf.mul (good_intact K)).no_pair (by have := h.high; omega)
  have hh := congrArg (fun x : R => pderiv (u + mass K) (pderiv u x)) he
  rw [discrepancy_eq] at hh
  simpa only [map_add,map_zero,hz,zero_add] using hh

end StanleyRed.Mirror
