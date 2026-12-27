import Conjectures.GeneralizedRamanujan.AffineChartAway.Integral
import Conjectures.GeneralizedRamanujan.AffineValuationClassification

namespace FFChart

/-- C3 for the function field argument. In the separating coordinate, the finite places
are exactly the valuation rings containing the integral closure of the polynomial ring. -/
theorem finite_places {k F : Type} [Field k] [Finite k] [Field F] [Algebra (RatFunc k) F]
    [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F] (v : ValuationSubring F)
    (hv : algebraMap (RatFunc k) F RatFunc.X ∉ v)
    (hw : ∀ w : ValuationSubring F, IsDiscreteValuationRing w → w ≠ v →
      algebraMap (RatFunc k) F RatFunc.X ∈ w) :
    ∃ (R : Subring F) (_ : IsDedekindDomain R) (_ : IsFractionRing R F),
    ∃ e : IsDedekindDomain.HeightOneSpectrum R ≃
      {w : ValuationSubring F // IsDiscreteValuationRing w ∧ w ≠ v},
    ∀ P, (e P).val = (P.valuation F).valuationSubring := by
  let : Algebra (Polynomial k) F := Algebra.compHom F (algebraMap (Polynomial k) (RatFunc k))
  let : IsScalarTower (Polynomial k) (RatFunc k) F :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let B := ↥(FunctionField.ringOfIntegers k F)
  let R := (FunctionField.ringOfIntegers k F).toSubring
  let t := algebraMap (Polynomial k) B Polynomial.X
  have ht : algebraMap (Polynomial k) F Polynomial.X = algebraMap B F t :=
    IsScalarTower.algebraMap_apply (Polynomial k) B F _
  have he : algebraMap B F t = algebraMap (RatFunc k) F RatFunc.X := by
    rw [← ht, IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k) F, RatFunc.algebraMap_X]
  rw [← he] at hv hw
  have h (w : ValuationSubring F) :
      (IsDiscreteValuationRing w ∧ ∀ b : B, algebraMap B F b ∈ w) ↔
      (IsDiscreteValuationRing w ∧ w ≠ v) := by
    refine and_congr_right fun hd => ⟨fun ha h => hv (h ▸ ha t), ?_⟩
    intro hn b
    have hi : IsIntegral (Polynomial k) (algebraMap B F b) := b.2
    exact (bounds _ hi).1 w (ht.symm ▸ hw w hd hn)
  obtain ⟨e,heq⟩ := Conjectures.GeneralizedRamanujan.AffineValuationClassification B F
  exact ⟨R, inferInstanceAs (IsDedekindDomain B), inferInstanceAs (IsFractionRing B F),
    e.trans (Equiv.subtypeEquivRight h), heq⟩

end FFChart
