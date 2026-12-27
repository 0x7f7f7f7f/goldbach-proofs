import Mathlib

theorem Conjectures.Bsd.DeltaMinAbsNormRealRpowTangentApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (1 : ℝ) ≤ (Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ) ∧ (Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ) ≤ 1 + ((Δmin.absNorm : ℝ) - 1) / 12 ∧ 1 + ((Δmin.absNorm : ℝ) - 1) / 12 ≤ (Δmin.absNorm : ℝ) := by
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
  have ht1 : (1 : ℝ) ≤ (Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ) := Real.one_le_rpow hge (by norm_num)
  have ht0 : (0 : ℝ) ≤ (Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ) := le_trans zero_le_one ht1
  have ht12 : ((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) ^ 12 = (Δmin.absNorm : ℝ) := by
    rw [← Real.rpow_natCast _ 12, ← Real.rpow_mul (le_of_lt hposR)]
    norm_num
  have hfact : (0 : ℝ) ≤ (((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) - 1) ^ 2 * (((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) ^ 10 + 2 * ((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) ^ 9 + 3 * ((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) ^ 8 + 4 * ((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) ^ 7 + 5 * ((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) ^ 6 + 6 * ((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) ^ 5 + 7 * ((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) ^ 4 + 8 * ((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) ^ 3 + 9 * ((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) ^ 2 + 10 * ((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) + 11) := by positivity
  have hid : 11 + ((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) ^ 12 - 12 * ((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) = (((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) - 1) ^ 2 * (((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) ^ 10 + 2 * ((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) ^ 9 + 3 * ((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) ^ 8 + 4 * ((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) ^ 7 + 5 * ((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) ^ 6 + 6 * ((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) ^ 5 + 7 * ((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) ^ 4 + 8 * ((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) ^ 3 + 9 * ((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) ^ 2 + 10 * ((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) + 11) := by ring
  have htang : (Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ) ≤ 1 + ((Δmin.absNorm : ℝ) - 1) / 12 := by linarith
  have hlin : 1 + ((Δmin.absNorm : ℝ) - 1) / 12 ≤ (Δmin.absNorm : ℝ) := by linarith
  exact ⟨ht1, htang, hlin⟩
