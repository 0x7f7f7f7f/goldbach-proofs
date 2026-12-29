import Conjectures.LanglandsBridges.TenParameterContactChart.Expansion

noncomputable section
open scoped Classical
open MvPolynomial
namespace TC.Split

variable {V J R : Type} [CommRing R] [Fintype V]
variable {wt : V → ℕ} {u : J → V} {H : MvPolynomial V R} {t : ℕ}
variable {P : V → MvPolynomial V R}

theorem SectionData.no_tail (hP : SectionData wt u H P) (j : J) (i : V) :
    pderiv (u j) (P i) = 0 := by
  rw [← hP.erase i,diff_drop]

theorem SectionData.no_tail_bind (hP : SectionData wt u H P) (j : J) (p : MvPolynomial V R) :
    pderiv (u j) (bind₁ P p) = 0 := by
  have he : bind₁ (drop u) (bind₁ P p) = bind₁ P p := by
    rw [bind₁_bind₁,show (fun k => bind₁ (drop u) (P k)) = P from funext hP.erase]
  rw [← he,diff_drop]

theorem SectionData.offset_hom (hp : SectionData wt u H P) (j : J) :
    Hom wt (offset u P j) 0 (wt (u j)) :=
  (Hom.X _ _).sub (hp.hom _)

theorem SectionData.offset_const (hp : SectionData wt u H P) (hw : ∀ i, 0 < wt i) (j : J) :
    constantCoeff (offset u P j) = 0 := (hp.offset_hom j).constant_zero (hw _).ne

variable [DecidableEq J]

theorem SectionData.diff_offset (hP : SectionData wt u H P)
    (hi : Function.Injective u) (i j : J) :
    pderiv (u i) (offset u P j) = if i = j then 1 else 0 := by
  rw [offset,map_sub,hP.no_tail,sub_zero]
  by_cases he : i = j
  · rw [ite_eq_left he,he,pderiv_X_self]
  rw [ite_eq_right he,pderiv_X_of_ne (hi.ne (Ne.symm he))]

theorem SectionData.offset_linear (hP : SectionData wt u H P)
    (hi : Function.Injective u) (i j : J) :
    (offset u P i).coeff (Finsupp.single (u j) 1) = if i = j then 1 else 0 := by
  rw [← constant_diff,hP.diff_offset hi]
  by_cases he : i = j
  · rw [ite_eq_left he,ite_eq_left he.symm,map_one]
  rw [ite_eq_right he,ite_eq_right (Ne.symm he),map_zero]

theorem SectionData.term (hP : SectionData wt u H P)
    (hi : Function.Injective u) (hw : ∀ i, 0 < wt i)
    (i j k l : J) (p : MvPolynomial V R) :
    constantCoeff (pderiv (u j) (pderiv (u i) (p * offset u P k * offset u P l))) =
      ((if i = k then constantCoeff p else 0) * (if j = l then 1 else 0) +
       (if j = k then constantCoeff p else 0) * (if i = l then 1 else 0)) := by
  simp only [pderiv_mul,map_add,map_mul,hP.offset_const hw,mul_zero,zero_mul,zero_add,add_zero,
    hP.diff_offset hi]
  split_ifs <;> simp

variable [Fintype J]

theorem SectionData.hessian (hP : SectionData wt u H P)
    (hi : Function.Injective u) (hw : ∀ i, 0 < wt i)
    {N : Matrix J J (MvPolynomial V R)} (he : H = bind₁ P H + quad N (offset u P)) (i j : J) :
    hess u H i j = constantCoeff (N i j) + constantCoeff (N j i) := by
  change (pderiv (u i) H).coeff _ = _
  rw [← constant_diff,he,map_add,hP.no_tail_bind,zero_add]
  simp only [quad,map_sum,hP.term hi hw,Finset.sum_add_distrib,mul_ite,
    mul_zero,mul_one,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

end TC.Split
