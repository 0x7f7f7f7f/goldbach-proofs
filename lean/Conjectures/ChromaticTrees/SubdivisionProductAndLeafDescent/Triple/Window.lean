import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Triple.Layers

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Triple
open Polynomial RTree

open MvPolynomial (pderiv)
variable {A M D B : RTree} {b j : ℕ} {f : R[X]}

def branch (A M D : RTree) := M.L * A.D * D.D
def opened (A M D : RTree) := M.L * (A.L + D.L)
def marked (A M D : RTree) := M.L * (A.D + D.D)

def main (A M D B : RTree) := branch A M D - branch B B B
def side (A M D B : RTree) := opened A M D - opened B B B

theorem close_branch (A M D : RTree) :
    closeP (branch A M D) = (graftR (graftR M A) D).U := by
  rw [← closeP_L,L_graftR,L_graftR]
  rfl

theorem main_closed (he : (graftR (graftR M A) D).U = (graftR (graftR B B) B).U) :
    closeP (main A M D B) = 0 := by
  rw [main,map_sub,close_branch,close_branch,he,sub_self]

theorem open_deriv (h : A.order = b) : dcoeff b A.L = 0 :=
  dcoeff_L_high A (fun _ hy => (child_lt hy).trans_eq h)

theorem attached_deriv (h : A.order = b) : dcoeff b A.D = 1 := by
  subst b
  rw [D_eq,map_add,open_deriv rfl,dcoeff_C,pderiv_U_high _ (fun _ hy => child_lt hy)]
  rw [← A.L_degree,A.L_monic.coeff_natDegree,map_one,zero_add]

theorem branch_high (ha : A.order = b) (hm : M.order = b) (hd : D.order = b)
    (hj : b < j) : dcoeff j (branch A M D) = 0 := by
  have h : dcoeff j M.L = 0 := dcoeff_L_high M (fun _ hy =>
    (child_lt hy).trans (hm.trans_lt hj))
  rw [branch,dcoeff_mul,dcoeff_mul,h,A.dcoeff_D_high (ha.trans_lt hj),
    D.dcoeff_D_high (hd.trans_lt hj)]
  simp

theorem main_bound (ha : A.order = B.order) (hm : M.order = B.order)
    (hd : D.order = B.order) (he : closeP (main A M D B) = 0) :
    (main A M D B).natDegree ≤ B.order := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  have h := congrArg (pderiv j) he
  rw [pderiv_closeP,map_zero,main,map_sub (dcoeff j),branch_high ha hm hd hj,
    branch_high rfl rfl rfl hj,sub_zero,map_zero,add_zero] at h
  exact h

theorem first_mark (ha : A.order = b) (hm : M.order = b) (hd : D.order = b) :
    dcoeff b (branch A M D) = marked A M D := by
  rw [branch,dcoeff_mul,dcoeff_mul,open_deriv hm,attached_deriv ha,attached_deriv hd,marked]
  ring

theorem second_mark (ha : A.order = b) (hm : M.order = b) (hd : D.order = b) :
    dcoeff b (marked A M D) = M.L + M.L := by
  rw [marked,dcoeff_mul,open_deriv hm,map_add,attached_deriv ha,attached_deriv hd]
  ring

theorem marked_eq (A M D : RTree) :
    marked A M D = opened A M D + M.L * C (A.U + D.U) := by
  rw [marked,opened,D_eq,D_eq,map_add]
  ring

theorem marked_coeff (hm : M.order = b) :
    (marked A M D).coeff b = (opened A M D).coeff b + (A.U + D.U) := by
  rw [marked_eq,coeff_add,coeff_mul_C,← hm,← M.L_degree,M.L_monic.coeff_natDegree,one_mul]

theorem side_bound (ha : A.order = B.order) (hm : M.order = B.order)
    (hd : D.order = B.order) (hf : (main A M D B).natDegree ≤ B.order) :
    (side A M D B).natDegree ≤ B.order := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  have hh := congrArg (pderiv B.order) (coeff_eq_zero_of_natDegree_lt (hf.trans_lt hj))
  have l : (M.L * C (A.U + D.U)).natDegree < j :=
    (natDegree_mul_C_le _ _).trans_lt (by rw [L_degree,hm]; exact hj)
  have r : (B.L * C (B.U + B.U)).natDegree < j :=
    (natDegree_mul_C_le _ _).trans_lt (by rw [L_degree]; exact hj)
  rw [← coeff_dcoeff,main,map_sub,first_mark ha hm hd,first_mark rfl rfl rfl,marked_eq,
    marked_eq,coeff_sub,coeff_add,coeff_add,coeff_eq_zero_of_natDegree_lt l,
    coeff_eq_zero_of_natDegree_lt r,add_zero,add_zero,map_zero] at hh
  rw [side,coeff_sub]
  exact hh

/-- The repeated mark supplies the coefficient bracket missing from the
informal argument. Both orders of differentiation contribute. -/
theorem twice_closed (he : closeP f = 0) (b : ℕ) :
    (dcoeff b f).coeff b + (dcoeff b f).coeff b + closeP (dcoeff b (dcoeff b f)) = 0 := by
  have h := congrArg (pderiv b) (congrArg (pderiv b) he)
  rwa [pderiv_closeP,map_add,← coeff_dcoeff,pderiv_closeP,map_zero,map_zero,← add_assoc] at h

theorem square_marker (ha : A.order = B.order) (hm : M.order = B.order)
    (hd : D.order = B.order) (he : closeP (main A M D B) = 0) :
    closeP ((M.L-B.L) + ((A.L-B.L) + (D.L-B.L))) + (side A M D B).coeff B.order = 0 := by
  have h := twice_closed he B.order
  rw [main,map_sub,first_mark ha hm hd,first_mark rfl rfl rfl,map_sub (dcoeff B.order),
    second_mark ha hm hd,second_mark rfl rfl rfl,coeff_sub,marked_coeff hm,marked_coeff rfl,
    map_sub,map_add,map_add,closeP_L,closeP_L] at h
  rw [map_add,map_add,map_sub,map_sub,map_sub,closeP_L,closeP_L,closeP_L,closeP_L,
    side,coeff_sub]
  apply mul_left_cancel₀ (two_ne_zero (α:=R))
  rw [mul_zero,← h]
  ring

end StanleyRed.Triple
