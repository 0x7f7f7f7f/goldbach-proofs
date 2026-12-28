import Mathlib

theorem Conjectures.Bsd.DeltaMinAbsNormRealRpowTwelfthRootOrderApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; ∀ (y : ℝ), 0 ≤ y → ((y ^ 12 < (Δmin.absNorm : ℝ) ↔ y < (Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) ∧ (y ^ 12 ≤ (Δmin.absNorm : ℝ) ↔ y ≤ (Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ))) := by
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
  have hroot12 : ((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) ^ 12 = (Δmin.absNorm : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_trans zero_le_one hge)]
    norm_num
  have hrootnn : 0 ≤ (Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ) :=
    Real.rpow_nonneg (le_trans zero_le_one hge) _
  intro y hy
  constructor
  · constructor
    · intro hlt
      by_contra hcon
      push_neg at hcon
      have hle : ((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) ^ 12 ≤ y ^ 12 :=
        pow_le_pow_left₀ hrootnn hcon 12
      rw [hroot12] at hle
      exact not_lt_of_ge hle hlt
    · intro hlt
      have hpow : y ^ 12 < ((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) ^ 12 :=
        pow_lt_pow_left₀ hlt hy (by norm_num)
      rwa [hroot12] at hpow
  · constructor
    · intro hle
      by_contra hcon
      push_neg at hcon
      have hpow : ((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) ^ 12 < y ^ 12 :=
        pow_lt_pow_left₀ hcon hrootnn (by norm_num)
      rw [hroot12] at hpow
      exact not_lt_of_ge hle hpow
    · intro hle
      have hpow : y ^ 12 ≤ ((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) ^ 12 :=
        pow_le_pow_left₀ hy hle 12
      rwa [hroot12] at hpow
