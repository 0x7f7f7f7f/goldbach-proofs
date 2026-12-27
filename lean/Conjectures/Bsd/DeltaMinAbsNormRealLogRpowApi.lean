import Mathlib
import Conjectures.Bsd.DeltaMinAbsNormRealLogApi

theorem Conjectures.Bsd.DeltaMinAbsNormRealLogRpowApi : (∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; 0 ≤ Real.log ((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) ∧ Real.log ((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) = Real.log (Δmin.absNorm : ℝ) / 12 ∧ Real.log ((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) ≤ ((Δmin.absNorm : ℝ) - 1) / 12) := by
  intro K _ _ _ E _ _ Δmin
  have h : 0 ≤ Real.log (Δmin.absNorm : ℝ) ∧ Real.exp (Real.log (Δmin.absNorm : ℝ)) = (Δmin.absNorm : ℝ) ∧ Real.log (Δmin.absNorm : ℝ) ≤ (Δmin.absNorm : ℝ) - 1 :=
    Conjectures.Bsd.DeltaMinAbsNormRealLogApi K E
  have hp : 0 < (Δmin.absNorm : ℝ) := (Real.exp_pos _).trans_eq h.2.1
  rw [Real.log_rpow hp]
  exact ⟨mul_nonneg (by norm_num) h.1, by ring, by linarith only [h.2.2]⟩
