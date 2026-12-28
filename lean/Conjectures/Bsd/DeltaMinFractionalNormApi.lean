import Mathlib

open scoped Pointwise

theorem Conjectures.Bsd.DeltaMinFractionalNormApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ FractionalIdeal.absNorm (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) = (Ideal.absNorm Δmin : ℚ) ∧ 0 < FractionalIdeal.absNorm (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) ∧ 1 ≤ FractionalIdeal.absNorm (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) ∧ (FractionalIdeal.absNorm (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) = 1 ↔ Δmin = ⊤) ∧ (Δmin ≠ ⊤ → 2 ≤ FractionalIdeal.absNorm (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)) ∧ FractionalIdeal.absNorm ((Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)⁻¹) = (Ideal.absNorm Δmin : ℚ)⁻¹ ∧ 0 < FractionalIdeal.absNorm ((Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)⁻¹) ∧ FractionalIdeal.absNorm ((Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)⁻¹) ≤ 1 ∧ (FractionalIdeal.absNorm ((Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)⁻¹) = 1 ↔ Δmin = ⊤) ∧ FractionalIdeal.absNorm (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) * FractionalIdeal.absNorm ((Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)⁻¹) = 1 ∧ (∀ J : Ideal (NumberField.RingOfIntegers K), FractionalIdeal.absNorm (J : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) = (Ideal.absNorm J : ℚ) ∧ FractionalIdeal.absNorm ((Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) * (J : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)) = (Ideal.absNorm Δmin : ℚ) * (Ideal.absNorm J : ℚ) ∧ (J ≠ ⊥ → FractionalIdeal.absNorm ((J : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) / (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)) = (Ideal.absNorm J : ℚ) / (Ideal.absNorm Δmin : ℚ))) ∧ ∀ n : ℕ, FractionalIdeal.absNorm ((Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) ^ n) = (Ideal.absNorm Δmin : ℚ) ^ n) := by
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
  have hposN : 0 < Ideal.absNorm Δmin :=
    Nat.pos_of_ne_zero (fun h => hne (by simpa using Ideal.absNorm_eq_zero_iff.mp h))
  have hiffN : Ideal.absNorm Δmin = 1 ↔ Δmin = ⊤ := by
    constructor
    · intro h
      have hmem : ((Ideal.absNorm Δmin : NumberField.RingOfIntegers K)) ∈ Δmin := Ideal.absNorm_mem Δmin
      rw [h] at hmem
      exact Ideal.eq_top_of_isUnit_mem Δmin (by simpa using hmem) isUnit_one
    · intro h
      rw [h]
      exact Ideal.absNorm_top
  have hcoe : ∀ J : Ideal (NumberField.RingOfIntegers K), FractionalIdeal.absNorm (J : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) = (Ideal.absNorm J : ℚ) := by
    intro J
    have h1 : (1 : nonZeroDivisors (NumberField.RingOfIntegers K)) • (J : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) =
        Submodule.map (Algebra.linearMap (NumberField.RingOfIntegers K) K) J := by
      first
        | ext x
          simp [IsLocalization.coeSubmodule, FractionalIdeal.mem_coeIdeal]
        | simp [IsLocalization.coeSubmodule]
        | rfl
    rw [FractionalIdeal.absNorm_eq' 1 J h1]
    simp
  have hN : FractionalIdeal.absNorm (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) = (Ideal.absNorm Δmin : ℚ) := hcoe Δmin
  have hNpos : (0 : ℚ) < (Ideal.absNorm Δmin : ℚ) := by exact_mod_cast hposN
  have hNge : (1 : ℚ) ≤ (Ideal.absNorm Δmin : ℚ) := by exact_mod_cast hposN
  have hiff : FractionalIdeal.absNorm (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) = 1 ↔ Δmin = ⊤ := by
    rw [hN]
    constructor
    · intro h
      exact hiffN.mp (by exact_mod_cast h)
    · intro h
      rw [hiffN.mpr h]
      norm_num
  have hgap : Δmin ≠ ⊤ → (2 : ℚ) ≤ FractionalIdeal.absNorm (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) := by
    intro htop
    rw [hN]
    have h2 : 2 ≤ Ideal.absNorm Δmin := by
      have h1 : Ideal.absNorm Δmin ≠ 1 := fun h => htop (hiffN.mp h)
      omega
    exact_mod_cast h2
  have hmul : FractionalIdeal.absNorm (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) * FractionalIdeal.absNorm ((Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)⁻¹) = 1 := by
    have h := congrArg FractionalIdeal.absNorm (mul_inv_cancel₀ hF)
    simpa [map_mul] using h
  have hinv : FractionalIdeal.absNorm ((Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)⁻¹) = (Ideal.absNorm Δmin : ℚ)⁻¹ := by
    rw [← hN]
    exact eq_inv_of_mul_eq_one_right hmul
  have hinvpos : 0 < FractionalIdeal.absNorm ((Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)⁻¹) := by
    rw [hinv]
    exact inv_pos.mpr hNpos
  have hinvle : FractionalIdeal.absNorm ((Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)⁻¹) ≤ 1 := by
    rw [hinv]
    exact inv_le_one_of_one_le₀ hNge
  have hinviff : FractionalIdeal.absNorm ((Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)⁻¹) = 1 ↔ Δmin = ⊤ := by
    rw [hinv]
    constructor
    · intro h
      have h1 : (Ideal.absNorm Δmin : ℚ) = 1 := by
        have h2 := congrArg Inv.inv h
        simpa using h2
      exact hiffN.mp (by exact_mod_cast h1)
    · intro h
      rw [hiffN.mpr h]
      norm_num
  refine ⟨hbot, hN, by rw [hN]; exact hNpos, by rw [hN]; exact hNge, hiff, hgap,
    hinv, hinvpos, hinvle, hinviff, hmul, fun J => ⟨hcoe J, ?_, ?_⟩, fun n => ?_⟩
  · rw [map_mul, hN, hcoe J]
  · intro hJ
    have hdiv : (J : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) / (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) = (J : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) * (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)⁻¹ := div_eq_mul_inv _ _
    rw [hdiv, map_mul, hcoe J, hinv, div_eq_mul_inv]
  · rw [map_pow, hN]
