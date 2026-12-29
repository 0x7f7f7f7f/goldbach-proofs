import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Decoration.Near
import Mathlib.Algebra.MvPolynomial.Funext

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

/-! Positive sums of squares over the coefficient ring. -/
noncomputable section
namespace StanleyRed.Decoration
open Polynomial RTree
open scoped Classical
variable {ι : Type} {s : Multiset ι}

theorem zero_squares {f : ι → R} (h : over s (fun t => f t * f t) = 0)
    {x : ι} (hx : x ∈ s) : f x = 0 := by
  obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hx
  apply MvPolynomial.funext
  intro e
  have he := congrArg (MvPolynomial.eval e) h
  rw [over_hom, over, Multiset.map_cons, Multiset.sum_cons, map_mul, map_zero] at he
  have hr : 0 ≤ over t (fun i => MvPolynomial.eval e (f i * f i)) := by
    apply Multiset.sum_nonneg
    intro z hz
    obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp hz
    rw [map_mul]
    exact mul_self_nonneg _
  rw [map_zero]
  exact mul_self_eq_zero.mp (le_antisymm ((le_add_of_nonneg_right hr).trans he.le)
    (mul_self_nonneg _))

theorem square_degree {f : ι → R[X]} {n : ℕ}
    (h : (over s (fun i => f i ^ 2)).natDegree ≤ n) {x : ι} (hx : x ∈ s) :
    (f x).natDegree + (f x).natDegree ≤ n := by
  obtain ⟨t,ht,hm⟩ := Multiset.exists_max_image (s:=s) (fun i => (f i).natDegree)
    (by intro he; rw [he] at hx; exact Multiset.notMem_zero _ hx)
  have he : (f t).natDegree + (f t).natDegree ≤ n := by
    by_contra! hlt
    have hz := coeff_eq_zero_of_natDegree_lt (h.trans_lt hlt)
    rw [over_coeff] at hz
    have hq : over s (fun i => (f i).coeff (f t).natDegree *
        (f i).coeff (f t).natDegree) = 0 := by
      refine Eq.trans (over_congr ?_) hz
      intro a ha
      rw [pow_two, coeff_mul_add_eq_of_natDegree_le (hm a ha) (hm a ha)]
    have hn : f t ≠ 0 := by intro hn; rw [hn, natDegree_zero] at hlt; omega
    exact (leadingCoeff_ne_zero.mpr hn) (zero_squares hq ht)
  exact le_trans (Nat.add_le_add (hm x hx) (hm x hx)) he

theorem degree_le_diff {A B : RTree} (h : A.order = B.order) :
    (A.L-B.L).natDegree < B.order := by
  have hu := natDegree_sub_le A.L B.L
  rw [L_degree,L_degree,h,max_self] at hu
  apply lt_of_le_of_ne hu
  intro he
  have hn : A.L-B.L ≠ 0 := by intro hz; rw [hz,natDegree_zero] at he; exact B.order_pos.ne he
  have hq : (A.L-B.L).coeff (A.L-B.L).natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hn
  have h₁ := A.L_monic.coeff_natDegree
  have h₂ := B.L_monic.coeff_natDegree
  rw [L_degree,h] at h₁
  rw [L_degree] at h₂
  rw [he,coeff_sub,h₁,h₂,sub_self] at hq
  exact hq rfl

end StanleyRed.Decoration
