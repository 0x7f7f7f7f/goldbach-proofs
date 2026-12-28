import Mathlib

theorem Conjectures.Bsd.DeltaMinAbsNormRealRpowTwelfthSixthSqrtApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) ^ 6 = Real.sqrt (Δmin.absNorm : ℝ) ∧ (1 : ℝ) ≤ Real.sqrt (Δmin.absNorm : ℝ) ∧ (0 : ℝ) < (Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ) ∧ (Real.sqrt (Δmin.absNorm : ℝ) = 1 ↔ (Δmin.absNorm : ℝ) = 1)) := by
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
  have hsix : ((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) ^ 6 = Real.sqrt (Δmin.absNorm : ℝ) := by
    rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (le_of_lt hposR), show (1 / 12 : ℝ) * ((6 : ℕ) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hgesqrt : (1 : ℝ) ≤ Real.sqrt (Δmin.absNorm : ℝ) := Real.one_le_sqrt.mpr hge
  have hpos12 : (0 : ℝ) < (Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos hposR _
  have heqsqrt : Real.sqrt (Δmin.absNorm : ℝ) = 1 ↔ (Δmin.absNorm : ℝ) = 1 := by
    constructor
    · intro h1
      have h2 := congrArg (fun x : ℝ => x ^ 2) h1
      simp only [Real.sq_sqrt (le_of_lt hposR), one_pow] at h2
      exact h2
    · intro h1
      rw [h1]
      exact Real.sqrt_one
  exact ⟨hsix, hgesqrt, hpos12, heqsqrt⟩
