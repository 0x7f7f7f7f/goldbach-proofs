import Conjectures.GeneralizedRamanujan.AffineChartAway.Places
import Conjectures.GeneralizedRamanujan.SeparatingSinglePole

/- The affine chart in C3 of the function-field temperedness argument.
The separating coordinate is due to niansi-ai and the height-one place
classification is due to qubyyang. The integrality argument is adapted from
our private valuation estimates (Codex, Chandrasekhar). -/
theorem Conjectures.GeneralizedRamanujan.AffineChartAway : (by
  classical
  exact ∀ (k F : Type) [Field k] [Finite k] [Field F] [Algebra (RatFunc k) F] [FunctionField k F] (v : ValuationSubring F), IsDiscreteValuationRing v → ∃ (R : Subring F) (_ : IsDedekindDomain R) (_ : IsFractionRing R F), ∃ e : IsDedekindDomain.HeightOneSpectrum R ≃ {w : ValuationSubring F // IsDiscreteValuationRing w ∧ w ≠ v}, ∀ P, (e P).val = (P.valuation F).valuationSubring) := by
  intro k F _ _ _ _ _ v hv
  obtain ⟨e, _, hpole, haway, hsep⟩ :=
    Conjectures.GeneralizedRamanujan.SeparatingSinglePole k F v hv
  let : Algebra (RatFunc k) F := e.toAlgebra
  let : FiniteDimensional (RatFunc k) F := hsep.1
  let : Algebra.IsSeparable (RatFunc k) F := hsep.2
  exact FFChart.finite_places (k := k) v hpole haway
