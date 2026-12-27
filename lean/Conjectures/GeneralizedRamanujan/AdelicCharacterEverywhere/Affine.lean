import Mathlib
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Filter Topology Set WithZero
open scoped nonZeroDivisors RestrictedProduct
namespace ResearchSupport.Defs.Ramanujan
noncomputable section
variable {R : Type} [CommRing R] [IsDedekindDomain R]
  {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]

theorem properDVR (w : ValuationSubring K) [IsDiscreteValuationRing w] : w ≠ ⊤ := by
  intro h
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (IsDiscreteValuationRing.not_a_field w)
  have hy : (x.val)⁻¹ ∈ w := (le_of_eq h.symm : (⊤ : ValuationSubring K) ≤ w) (ValuationSubring.mem_top _)
  have hx0 : x.val ≠ 0 := fun h => hne (Subtype.ext h)
  have hu : IsUnit x := by
    refine ⟨⟨x, ⟨_,hy⟩, ?_, ?_⟩,rfl⟩
    · exact Subtype.ext (mul_inv_cancel₀ hx0)
    · exact Subtype.ext (inv_mul_cancel₀ hx0)
  exact hx hu

theorem affineValuationClassification (R F : Type) [CommRing R] [IsDedekindDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] :
    let S := {w : ValuationSubring F // IsDiscreteValuationRing w ∧ ∀ r : R, algebraMap R F r ∈ w}
    ∃ e : HeightOneSpectrum R ≃ S, ∀ P, (e P).val = (P.valuation F).valuationSubring := by
  intro S
  let f : HeightOneSpectrum R → S := fun P =>
    ⟨(P.valuation F).valuationSubring, inferInstance, fun r => P.valuation_le_one r⟩
  have inj : Function.Injective f := by
    intro P Q h
    have hh := ((P.valuation F).isEquiv_iff_valuationSubring (Q.valuation F)).mpr
      (congrArg Subtype.val h)
    apply asIdeal_injective
    ext r
    rw [← P.valuation_lt_one_iff_mem (K := F), ← Q.valuation_lt_one_iff_mem (K := F)]
    exact hh.lt_one_iff_lt_one
  have sur : Function.Surjective f := by
    rintro ⟨w, hw, hr⟩
    let i : R →+* w := (algebraMap R F).codRestrict w.toSubring hr
    let J := Ideal.comap i (IsLocalRing.maximalIdeal w)
    have hunit (d : R) (hd : d ∉ J) : w.valuation (algebraMap R F d) = 1 :=
      (w.valuation_eq_one_iff (i d)).mp (not_not.mp hd)
    have hJ : J ≠ ⊥ := by
      intro he
      apply properDVR w
      apply top_unique
      intro x _
      obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective R x
      have hb' : b ∉ J := by rw [he, Ideal.mem_bot]; exact nonZeroDivisors.ne_zero hb
      rw [← w.valuation_le_one_iff, map_div₀, hunit b hb', div_one]
      exact (w.valuation_le_one_iff _).mpr (hr a)
    let P : HeightOneSpectrum R := ⟨J, inferInstance, hJ⟩
    refine ⟨P, Subtype.ext ?_⟩
    change (P.valuation F).valuationSubring = w
    apply ValuationSubring.eq_of_le_of_ne_top _ _ (properDVR w)
    intro x hx
    obtain ⟨a,d,he⟩ := P.exists_primeCompl_mul_eq_of_integer x hx
    have ht := congrArg w.valuation he
    rw [map_mul, hunit d.val d.property, mul_one] at ht
    rw [← w.valuation_le_one_iff, ht]
    exact (w.valuation_le_one_iff _).mpr (hr a)
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,fun _ => rfl⟩


section CoordinateRing
variable {k F : Type} [Field k] [Finite k] [Field F]

theorem finiteConstants (w : ValuationSubring F) (e : k →+* F) (a : k) : e a ∈ w := by
  let _ := Fintype.ofFinite k
  by_cases ha : a = 0
  · simp [ha]
  have hc := Fintype.one_lt_card (α := k)
  rw [← w.valuation_le_one_iff, ← pow_le_one_iff_of_nonneg zero_le (show Fintype.card k - 1 ≠ 0 by omega),
    ← map_pow, ← map_pow, FiniteField.pow_card_sub_one_eq_one a ha, map_one, map_one]

theorem integralAt (w : ValuationSubring F) (e : RatFunc k →+* F)
    (h : e RatFunc.X ∈ w) :
    letI : Algebra (Polynomial k) F := (e.comp (algebraMap (Polynomial k) (RatFunc k))).toAlgebra
    ∀ x : F, IsIntegral (Polynomial k) x → x ∈ w := by
  let alg : Algebra (Polynomial k) F := (e.comp (algebraMap (Polynomial k) (RatFunc k))).toAlgebra
  intro x hx
  have hp (p : Polynomial k) : algebraMap (Polynomial k) F p ∈ w := by
    change e (algebraMap (Polynomial k) (RatFunc k) p) ∈ w
    induction p using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add, map_add]; exact add_mem hf hg
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, map_mul, map_pow]
      exact mul_mem (finiteConstants w (e.comp RatFunc.C) a) (pow_mem h _)
  let algW : Algebra (Polynomial k) w :=
    ((algebraMap (Polynomial k) F).codRestrict w.toSubring hp).toAlgebra
  let _ : IsScalarTower (Polynomial k) w F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (Subring.isIntegrallyClosed_iff (S := w)).mp inferInstance (hx.tower_top (A := w))

theorem chartOfCoordinate (v : ValuationSubring F) (e : RatFunc k →+* F)
    (hv : e RatFunc.X ∉ v)
    (hw : ∀ w : ValuationSubring F, IsDiscreteValuationRing w → w ≠ v → e RatFunc.X ∈ w)
    (hfin : letI : Algebra (RatFunc k) F := e.toAlgebra
            FiniteDimensional (RatFunc k) F ∧ Algebra.IsSeparable (RatFunc k) F) :
    ∃ (R : Subring F) (_ : IsDedekindDomain R) (_ : IsFractionRing R F),
      ∃ b : HeightOneSpectrum R ≃ {w : ValuationSubring F // IsDiscreteValuationRing w ∧ w ≠ v},
      ∀ P, (b P).val = (P.valuation F).valuationSubring := by
  let _ : Algebra (RatFunc k) F := e.toAlgebra
  let _ : Algebra (Polynomial k) F := (e.comp (algebraMap (Polynomial k) (RatFunc k))).toAlgebra
  let _ : IsScalarTower (Polynomial k) (RatFunc k) F :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : FunctionField k F := hfin.1
  let _ : Algebra.IsSeparable (RatFunc k) F := hfin.2
  let R := (FunctionField.ringOfIntegers k F).toSubring
  let _ : IsDedekindDomain R := inferInstanceAs (IsDedekindDomain (FunctionField.ringOfIntegers k F))
  let _ : IsFractionRing R F := inferInstanceAs (IsFractionRing (FunctionField.ringOfIntegers k F) F)
  obtain ⟨f,hf⟩ := affineValuationClassification R F
  have hiff (w : ValuationSubring F) :
      (IsDiscreteValuationRing w ∧ ∀ r : R, algebraMap R F r ∈ w) ↔
        IsDiscreteValuationRing w ∧ w ≠ v := by
    refine and_congr_right (fun wd => ⟨fun he heq => ?_, fun hne r => ?_⟩)
    · subst w
      apply hv
      have ht : algebraMap (Polynomial k) F Polynomial.X ∈ R := isIntegral_algebraMap
      have ht' : algebraMap (Polynomial k) F Polynomial.X ∈ v := he ⟨_, ht⟩
      change e (algebraMap (Polynomial k) (RatFunc k) Polynomial.X) ∈ v at ht'
      rwa [RatFunc.algebraMap_X] at ht'
    · exact integralAt w e (hw w wd hne) r.val r.property
  exact ⟨R, inferInstance, inferInstance, f.trans (Equiv.subtypeEquivRight hiff), hf⟩
end CoordinateRing
end
end ResearchSupport.Defs.Ramanujan
