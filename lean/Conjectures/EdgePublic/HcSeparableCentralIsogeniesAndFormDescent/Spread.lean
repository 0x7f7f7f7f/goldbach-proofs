import Mathlib

namespace IsoDesc

open Polynomial

private theorem redundantDerivative {R : Type} [CommRing R]
    (D Q : StandardEtalePair R) (hf : D.f = Q.f)
    (hg : D.g = Q.g * derivative Q.f) : Nonempty (D.Ring ≃ₐ[R] Q.Ring) := by
  have hD : D.HasMap Q.X := by
    unfold StandardEtalePair.HasMap
    rw [hf, hg, map_mul]
    exact ⟨Q.hasMap_X.1, Q.hasMap_X.2.mul (Q.hasMap_X.isUnit_derivative_f Q)⟩
  have hQ : Q.HasMap D.X := by
    have hu := D.hasMap_X.2
    rw [hg, map_mul] at hu
    exact ⟨hf ▸ D.hasMap_X.1, isUnit_of_dvd_unit (dvd_mul_right _ _) hu⟩
  exact ⟨AlgEquiv.ofAlgHom (D.lift _ hD) (Q.lift _ hQ)
    (Q.hom_ext (by simp)) (D.hom_ext (by simp))⟩

private theorem spreadLift {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    (Q : StandardEtalePresentation R T) (P : Type) [CommRing P] [Algebra P R]
    (hf : Q.f ∈ lifts (algebraMap P R)) (hg : Q.g ∈ lifts (algebraMap P R)) :
    ∃ E : StandardEtalePair P, Nonempty (TensorProduct P R E.Ring ≃ₐ[R] T) := by
  obtain ⟨f, hfm, -, hmon⟩ := lifts_and_natDegree_eq_and_monic hf Q.monic_f
  obtain ⟨g, hgm⟩ := (mem_lifts _).mp hg
  let E : StandardEtalePair P :=
    ⟨f, hmon, g * derivative f, g, 0, 1, by simp [mul_comm]⟩
  let V : StandardEtalePresentation P E.Ring :=
    ⟨E, E.X, E.hasMap_X, by simpa using (Function.bijective_id (α := E.Ring))⟩
  obtain ⟨e⟩ := redundantDerivative (E.map (algebraMap P R)) Q.P hfm (by
    change (g * derivative f).map (algebraMap P R) = Q.g * derivative Q.f
    rw [Polynomial.map_mul, ← derivative_map, hfm, hgm])
  exact ⟨E, ⟨(V.baseChange (T := R)).equivRing.trans (e.trans Q.equivRing.symm)⟩⟩

theorem spread : ∀ (F R T : Type) [Field F] [CommRing R] [Algebra F R] [CommRing T] [Algebra R T]
 [Algebra.IsStandardEtale R T],
 (∃ (C : Subalgebra F R) (_ : Algebra.FiniteType F C) (E : StandardEtalePair C),
    Nonempty (TensorProduct C R E.Ring ≃ₐ[R] T)) ∧
 ∀ (P : Type) [CommRing P] [Algebra P R], Function.Surjective (algebraMap P R) →
 ∃ E : StandardEtalePair P, Nonempty (TensorProduct P R E.Ring ≃ₐ[R] T) := by
  intro F R T _ _ _ _ _ _
  obtain ⟨Q⟩ := Algebra.IsStandardEtale.nonempty_standardEtalePresentation (R := R) (S := T)
  constructor
  · classical
    let s : Set R := (Q.f.coeffs : Set R) ∪ (Q.g.coeffs : Set R)
    let C := Algebra.adjoin F s
    have hs : s.Finite := Q.f.coeffs.finite_toSet.union Q.g.coeffs.finite_toSet
    have hr : s ⊆ Set.range (algebraMap C R) :=
      fun x hx => ⟨⟨x, Algebra.subset_adjoin hx⟩, rfl⟩
    refine ⟨C, Algebra.FiniteType.adjoin_of_finite hs, spreadLift Q C ?_ ?_⟩
    · exact (lifts_iff_coeffs_subset_range _).mpr (Set.subset_union_left.trans hr)
    · exact (lifts_iff_coeffs_subset_range _).mpr (Set.subset_union_right.trans hr)
  · intro P _ _ h
    exact spreadLift Q P ((lifts_iff_coeff_lifts _).mpr fun _ => h _)
      ((lifts_iff_coeff_lifts _).mpr fun _ => h _)

end IsoDesc
