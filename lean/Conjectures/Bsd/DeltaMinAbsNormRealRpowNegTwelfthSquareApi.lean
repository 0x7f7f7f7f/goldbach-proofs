import Mathlib

theorem Conjectures.Bsd.DeltaMinAbsNormRealRpowNegTwelfthSquareApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (((Δmin.absNorm : ℝ) ^ (-1 / 12 : ℝ)) ^ 2 = (Δmin.absNorm : ℝ) ^ (-1 / 6 : ℝ) ∧ (0 : ℝ) < (Δmin.absNorm : ℝ) ^ (-1 / 6 : ℝ) ∧ (Δmin.absNorm : ℝ) ^ (-1 / 6 : ℝ) ≤ 1 ∧ ((Δmin.absNorm : ℝ) ^ (-1 / 6 : ℝ) = 1 ↔ (Δmin.absNorm : ℝ) = 1)) := by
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
  have hsq : ((Δmin.absNorm : ℝ) ^ (-1 / 12 : ℝ)) ^ 2 = (Δmin.absNorm : ℝ) ^ (-1 / 6 : ℝ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hposR)]
    norm_num
  have hpos6 : (0 : ℝ) < (Δmin.absNorm : ℝ) ^ (-1 / 6 : ℝ) := Real.rpow_pos_of_pos hposR _
  have hle6 : (Δmin.absNorm : ℝ) ^ (-1 / 6 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hge (by norm_num)
  have heq6 : (Δmin.absNorm : ℝ) ^ (-1 / 6 : ℝ) = 1 ↔ (Δmin.absNorm : ℝ) = 1 := by
    constructor
    · intro h1
      rcases eq_or_lt_of_le hge with heq | hgt
      · exact heq.symm
      · have hlt : (Δmin.absNorm : ℝ) ^ (-1 / 6 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hgt (by norm_num)
        linarith
    · intro h1
      rw [h1]
      exact Real.one_rpow _
  exact ⟨hsq, hpos6, hle6, heq6⟩
