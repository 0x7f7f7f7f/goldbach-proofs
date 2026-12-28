import Mathlib

theorem Conjectures.Bsd.DeltaMinFractionalInverseApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) ≠ 0 ∧ (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) ≤ 1 ∧ 1 ≤ (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)⁻¹ ∧ (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) * (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)⁻¹ = 1 ∧ (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)⁻¹ * (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) = 1 ∧ IsUnit (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) ∧ ((Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)⁻¹ = 1 ↔ Δmin = ⊤) ∧ ∀ J : Ideal (NumberField.RingOfIntegers K), ((J : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) / (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)) * (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) = (J : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) ∧ ((Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) * (J : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)) / (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) = (J : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) ∧ ∀ x : K, x ∈ (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)⁻¹ ↔ ∀ y : K, y ∈ (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) → x * y ∈ (1 : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)) := by
  intro K _ _ _ E _ _ Δmin
  have key : ∀ (f : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) → Ideal (NumberField.RingOfIntegers K)), (∀ v, f v ≠ 0) → finprod f ≠ 0 := by
    intro f hf
    by_cases h : (Function.mulSupport f).Finite
    · rw [finprod_eq_prod_of_mulSupport_subset f (s := h.toFinset) (by simp)]
      exact Finset.prod_ne_zero_iff.mpr (fun v _ => hf v)
    · rw [finprod_of_infinite_mulSupport h]
      exact one_ne_zero
  have hne : Δmin ≠ 0 := key _ (fun v => pow_ne_zero _ (by simpa using v.ne_bot))
  have hbot : Δmin ≠ ⊥ := by simpa using hne
  have hF : (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr hbot
  have hFle : (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) ≤ 1 := FractionalIdeal.coeIdeal_le_one
  have hmem : ∀ x : K, x ∈ (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)⁻¹ ↔ ∀ y : K, y ∈ (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) → x * y ∈ (1 : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) :=
    fun x => FractionalIdeal.mem_inv_iff hF
  have h1inv : (1 : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) ≤ (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)⁻¹ := by
    intro x hx
    rw [hmem x]
    intro y hy
    have h := FractionalIdeal.mul_mem_mul hx (hFle hy)
    simpa using h
  have hmulinv : (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) * (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)⁻¹ = 1 := mul_inv_cancel₀ hF
  have hinvmul : (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)⁻¹ * (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) = 1 := inv_mul_cancel₀ hF
  have hunit : IsUnit (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) := isUnit_iff_ne_zero.mpr hF
  have hinvone : (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)⁻¹ = 1 ↔ Δmin = ⊤ := by
    constructor
    · intro h
      have h1 : (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) = 1 := by
        have h2 := congrArg Inv.inv h
        simpa using h2
      simpa using FractionalIdeal.coeIdeal_eq_one.mp h1
    · intro h
      have htop : ((⊤ : Ideal (NumberField.RingOfIntegers K)) : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) = 1 := by
        first
          | exact FractionalIdeal.coeIdeal_eq_one.mpr Ideal.one_eq_top.symm
          | exact FractionalIdeal.coeIdeal_top
          | simp [FractionalIdeal.coeIdeal_eq_one]
      rw [h, htop, inv_one]
  refine ⟨hbot, hF, hFle, h1inv, hmulinv, hinvmul, hunit, hinvone, fun J => ?_⟩
  exact ⟨div_mul_cancel₀ (J : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) hF, mul_div_cancel_left₀ (J : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) hF, hmem⟩
