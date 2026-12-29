import Mathlib

theorem Conjectures.Liuxiv.SeparableReductionSupport : (∀ (A K : Type) [CommRing A] [IsDedekindDomain A]
  [Field K] [Algebra A K] [IsFractionRing A K] (f : Polynomial A),
  f.Monic → (f.map (algebraMap A K)).Separable →
  {P : Ideal A | P ≠ ⊥ ∧ P.IsPrime ∧
    ¬ (f.map (Ideal.Quotient.mk P)).Separable}.Finite) := by
  classical
  intro A K _ _ _ _ _ f hf hsep
  let a := f.resultant f.derivative
  have ha : a ≠ 0 := by
    let i := algebraMap A K
    have hi : Function.Injective i := IsFractionRing.injective A K
    change IsCoprime (f.map i) (Polynomial.derivative (f.map i)) at hsep
    rw [Polynomial.derivative_map] at hsep
    have hn := Polynomial.resultant_ne_zero _ _ hsep
    rw [Polynomial.natDegree_map_eq_of_injective hi, Polynomial.natDegree_map_eq_of_injective hi,
      Polynomial.resultant_map_map] at hn
    exact fun h => hn ((congrArg i h).trans (map_zero i))
  have hI : Ideal.span ({a} : Set A) ≠ 0 := by
    rwa [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  apply ((Ideal.finite_factors hI).image IsDedekindDomain.HeightOneSpectrum.asIdeal).subset
  rintro P ⟨hp, hpr, hbad⟩
  let v : IsDedekindDomain.HeightOneSpectrum A := ⟨P,hpr,hp⟩
  refine ⟨v,?_,rfl⟩
  change P ∣ Ideal.span ({a} : Set A)
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  by_contra h
  apply hbad
  haveI : P.IsMaximal := hpr.isMaximal hp
  letI := Ideal.Quotient.field P
  let i := Ideal.Quotient.mk P
  have hi : i a ≠ 0 := fun e => h ((Ideal.Quotient.eq_zero_iff_mem).mp e)
  change IsCoprime (f.map i) (Polynomial.derivative (f.map i))
  rw [Polynomial.derivative_map]
  apply (Polynomial.isUnit_resultant_iff_isCoprime (hf.map i)).mp
  refine (isUnit_iff_ne_zero).mpr ?_
  intro he
  apply hi
  unfold a
  rw [← Polynomial.resultant_map_map, ← hf.natDegree_map i]
  have hd : (f.derivative.map i).natDegree ≤ f.derivative.natDegree := Polynomial.natDegree_map_le
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hd
  rw [hk, Polynomial.resultant_add_right_deg _ _ _ _ _ le_rfl, he, mul_zero]
