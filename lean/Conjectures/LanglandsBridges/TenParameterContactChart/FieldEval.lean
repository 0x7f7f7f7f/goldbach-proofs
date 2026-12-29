import Conjectures.LanglandsBridges.TenParameterContactChart.Residual

noncomputable section
open scoped Classical
open MvPolynomial

namespace TC
variable {R : Type} [CommRing R] {q : A R}

theorem no_moving_diff (h : ∀ k, Sum.inr k ∉ q.vars) (i : I) (k : Fin 57) :
    Sum.inr k ∉ (pderiv i q).vars := by
  intro hk
  obtain ⟨m,hm,hk⟩ := (mem_vars_iff_mem_support _).mp hk
  rw [mem_support_iff,coeff_pderiv] at hm
  apply h k
  apply (mem_vars_iff_mem_support _).mpr
  refine ⟨m + Finsupp.single i 1,mem_support_iff.mpr (left_ne_zero_of_mul hm),?_⟩
  rw [Finsupp.mem_support_iff,Finsupp.add_apply]
  rw [Finsupp.mem_support_iff] at hk
  omega

theorem zero_base_eval (h : ∀ k, Sum.inr k ∉ q.vars) :
    atBaseZero q = C (constantCoeff q) := by
  change aeval (Split.drop baseIndex : I → A R) q = _
  rw [aeval_eq_constantCoeff_of_vars]
  · rfl
  intro i hi
  rcases i with i|i
  · exact Split.drop_hit baseIndex i
  exact False.elim (h i hi)

theorem zero_base_diff (h : ∀ k, Sum.inr k ∉ q.vars) (i : I) :
    atBaseZero (pderiv i q) = C (q.coeff (Finsupp.single i 1)) := by
  rw [zero_base_eval (no_moving_diff h i),constant_diff]

theorem zero_base_moving (k : Fin 57) :
    atBaseZero (X (.inr k) : A R) = X (.inr k) := by
  rw [atBaseZero,bind₁_X_right,Split.drop_miss _ (by rintro ⟨j,h⟩; cases h)]

theorem field_diff (i : Fin 128) {s : A R} {q : Fin 10 → A R}
    (hs : atBaseZero s = 0) (hd : atBaseZero (pderiv (.inl i) s) = 0)
    (hq : ∀ j, atBaseZero (q j) = 0) (hv : ∀ j k, Sum.inr k ∉ (q j).vars) :
    atBaseZero (pderiv (.inl i) (poly (-1) 1 q (X xi + s) (X yi))) =
      ∑ j, C ((q j).coeff (Finsupp.single (.inl i) 1)) * X xi ^ a j * X yi ^ b j := by
  have hx : pderiv (.inl i) (X xi : A R) = 0 := pderiv_X_of_ne (by simp [xi])
  have hy : pderiv (.inl i) (X yi : A R) = 0 := pderiv_X_of_ne (by simp [yi])
  have hxx : atBaseZero (X xi : A R) = X xi := zero_base_moving _
  have hyy : atBaseZero (X yi : A R) = X yi := zero_base_moving _
  simp only [poly,neg_mul,one_mul,map_add,map_neg,map_sum,pderiv_mul,pderiv_pow,hx,hy,
    zero_add,mul_zero,add_zero,map_mul,map_pow,hq,hs,hd,hxx,hyy,neg_zero]
  simp only [zero_base_diff (hv _)]

end TC
