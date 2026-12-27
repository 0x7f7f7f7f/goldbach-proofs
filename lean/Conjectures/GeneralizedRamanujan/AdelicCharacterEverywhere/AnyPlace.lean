import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere.SolePole
import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere.PeriodOnChart
open IsDedekindDomain
namespace ResearchSupport.Defs.Ramanujan
noncomputable section

/-- An affine chart omitting any one specified place, with no restriction
on its residue degree or on the initial rational-function parameter. -/
theorem arbitraryPlaceChart (k F : Type) [Field k] [Finite k] [Field F]
    [Algebra (RatFunc k) F] [FunctionField k F]
    (v : ValuationSubring F) [IsDiscreteValuationRing v] :
    ∃ (R : Subring F) (_ : IsDedekindDomain R) (_ : IsFractionRing R F),
      ∃ b : HeightOneSpectrum R ≃ {w : ValuationSubring F // IsDiscreteValuationRing w ∧ w ≠ v},
      ∀ P, (b P).val = (P.valuation F).valuationSubring := by
  obtain ⟨e, _, he, hf⟩ := separatingOfPole k F v (existsOnlyPole k F v)
  exact chartOfCoordinate v e he.1 he.2 hf

local instance completionAlgebra {F : Type} [Field F] (v : Place F) :
    Algebra F (LocalField v) :=
  (UniformSpace.Completion.coeRingHom.comp
    (WithVal.equiv v.val.valuation).symm.toRingHom).toAlgebra

set_option maxHeartbeats 600000 in
/-- For the completion of an arbitrary place, construct a Dedekind chart
of the complement on which every nontrivial continuous additive character
trivial on the diagonal has nontrivial restriction to that completion. -/
theorem characterAtArbitraryPlace (k F : Type) [Field k] [Finite k] [Field F]
    [Algebra (RatFunc k) F] [FunctionField k F] (v : Place F) :
    ∃ (R : Subring F) (_ : IsDedekindDomain R) (_ : IsFractionRing R F),
      ∃ b : HeightOneSpectrum R ≃ {w : ValuationSubring F // IsDiscreteValuationRing w ∧ w ≠ v.val},
      (∀ P, (b P).val = (P.valuation F).valuationSubring) ∧
      ∀ χ : FiniteAdeleRing R F × LocalField v → ℂˣ, Continuous χ →
        (∀ x y, χ (x + y) = χ x * χ y) →
        (∀ a, χ (diagonalAt R F (LocalField v) a) = 1) →
        (∃ x, χ x ≠ 1) → ∃ t, χ (placeInclusion R F (LocalField v) t) ≠ 1 := by
  have _ : IsDiscreteValuationRing v.val := v.property
  obtain ⟨R,hd,hf,b,hb⟩ := arbitraryPlaceChart k F v.val
  refine ⟨R,hd,hf,b,hb,?_⟩
  intro χ hc ha hdiag hn
  apply localCharacterNontrivial (placeInclusion R F (LocalField v))
    (diagonalAt R F (LocalField v)).range χ hc ha _ hn diagonalPlusPlace
  rintro _ ⟨t,rfl⟩
  exact hdiag t
end
end ResearchSupport.Defs.Ramanujan
