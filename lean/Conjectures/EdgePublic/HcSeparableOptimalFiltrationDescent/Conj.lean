import Conjectures.EdgePublic.HcSeparableOptimalFiltrationDescent.Seppoint

namespace OptDesc

theorem conj : let Mat:=fun (n:ℕ) (R:Type) => Matrix (Fin n) (Fin n) R
(∀ (L K A R N:Type) [Field L] [IsSepClosed L] [Field K] [Algebra L K]
 [IsAlgClosed K] [CommRing A] [Algebra L A] [CommRing R] [Algebra L R]
 [Algebra.FiniteType L R] [CommRing N] [Algebra L N] [Algebra.Smooth L N]
 (n t:ℕ) (a:Mat n A)
 (u w:Fin t → Mat n L),
 let J:=Ideal.span (Set.range (fun ij:Fin t×Fin n×Fin n =>
   ∑ k,(a ij.2.1 k*algebraMap L A (u ij.1 k ij.2.2)-
     algebraMap L A (w ij.1 ij.2.1 k)*a k ij.2.2)))
 ∀ (e:(A ⧸ J) ≃ₐ[L] R),
 (TensorProduct L K R ≃ₐ[K] TensorProduct L K N) →
 (∃ ξ:R →ₐ[L] K,True) →
 Algebra.Smooth L R ∧ ∃ g:A →ₐ[L] L,
   ∀ j:Fin t,(a.map g)*u j=w j*(a.map g)) := by
  intro Mat L K A R N _ _ _ _ _ _ _ _ _ _ _ _ _ n t a u w J e φ hξ
  obtain ⟨ξ, -⟩ := hξ
  have : Nontrivial R := by
    refine ⟨0, 1, fun h => zero_ne_one (α := K) ?_⟩
    simpa using congrArg ξ h
  have : Algebra.Smooth K (TensorProduct L K R) := Algebra.Smooth.of_equiv φ.symm
  have hs : Algebra.Smooth L R :=
    Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat K
  obtain ⟨x⟩ := seppoint L R
  let y := x.comp e.toAlgHom
  let g := y.comp (Ideal.Quotient.mkₐ L J)
  refine ⟨hs, g, fun j => ?_⟩
  ext i l
  have h : ∑ k, (a i k * algebraMap L A (u j k l) -
      algebraMap L A (w j i k) * a k l) ∈ J :=
    Ideal.subset_span ⟨(j,i,l), rfl⟩
  have hz : g (∑ k, (a i k * algebraMap L A (u j k l) -
      algebraMap L A (w j i k) * a k l)) = 0 :=
    (congrArg y (Ideal.Quotient.eq_zero_iff_mem.mpr h)).trans (map_zero y)
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simpa only [map_sum, map_sub, map_mul, g.commutes, Finset.sum_sub_distrib,
    sub_eq_zero, Algebra.algebraMap_self_apply, Matrix.map_apply] using hz

end OptDesc
