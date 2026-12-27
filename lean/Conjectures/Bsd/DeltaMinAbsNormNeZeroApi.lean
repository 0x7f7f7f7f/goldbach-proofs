import Mathlib

theorem Conjectures.Bsd.DeltaMinAbsNormNeZeroApi : (∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic], 0 < (finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat).absNorm) := by
  intro K _ _ _ E _
  rw [Nat.pos_iff_ne_zero,Ne,Ideal.absNorm_eq_zero_iff]
  apply finprod_ne_zero
  intro v
  exact pow_ne_zero _ v.ne_bot
