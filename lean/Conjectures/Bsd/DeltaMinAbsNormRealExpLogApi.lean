import Mathlib

theorem Conjectures.Bsd.DeltaMinAbsNormRealExpLogApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (1 : ℝ) ≤ Real.exp (Real.log (Δmin.absNorm : ℝ) / 12) ∧ Real.exp (Real.log (Δmin.absNorm : ℝ) / 12) = (Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ) ∧ Real.exp (Real.log (Δmin.absNorm : ℝ) / 12) ≤ (Δmin.absNorm : ℝ) := by
  intro K _ _ _ E _ _ Δmin
  have key : ∀ (f : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) → Ideal (NumberField.RingOfIntegers K)), (∀ v, f v ≠ 0) → finprod f ≠ 0 := by
    intro f hf
    by_cases h : (Function.mulSupport f).Finite
    · rw [finprod_eq_prod_of_mulSupport_subset f (s := h.toFinset) (by simp)]
      exact Finset.prod_ne_zero_iff.mpr (fun v _ => hf v)
    · rw [finprod_of_infinite_mulSupport h]
      exact one_ne_zero
  have hne : Δmin ≠ 0 := key _ (fun v => pow_ne_zero _ (by simpa using v.ne_bot))
  have hpos : 0 < Δmin.absNorm := Nat.pos_of_ne_zero (fun h => hne (by simpa using Ideal.absNorm_eq_zero_iff.mp h))
  have hge : (1 : ℝ) ≤ (Δmin.absNorm : ℝ) := by exact_mod_cast hpos
  have hposR : (0 : ℝ) < (Δmin.absNorm : ℝ) := lt_of_lt_of_le one_pos hge
  have heq : Real.exp (Real.log (Δmin.absNorm : ℝ) / 12) = (Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ) := by
    rw [Real.rpow_def_of_pos hposR]
    congr 1
    ring
  have hge1 : (1 : ℝ) ≤ Real.exp (Real.log (Δmin.absNorm : ℝ) / 12) := by
    rw [heq]
    exact Real.one_le_rpow hge (by norm_num)
  have hle : Real.exp (Real.log (Δmin.absNorm : ℝ) / 12) ≤ (Δmin.absNorm : ℝ) := by
    rw [heq]
    have h := Real.rpow_le_rpow_of_exponent_le hge (show (1 / 12 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at h
  exact ⟨hge1, heq, hle⟩
