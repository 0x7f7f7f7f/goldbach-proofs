import Mathlib

theorem Conjectures.Bsd.DeltaMinQuotientDualEndomorphismApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ Finite (NumberField.RingOfIntegers K ⧸ Δmin) ∧ IsArtinianRing (NumberField.RingOfIntegers K ⧸ Δmin) ∧ (∀ (M : Type*) [AddCommGroup M] [Module (NumberField.RingOfIntegers K) M] [NoZeroSMulDivisors (NumberField.RingOfIntegers K) M] (f : (NumberField.RingOfIntegers K ⧸ Δmin) →ₗ[NumberField.RingOfIntegers K] M), f = 0) ∧ (∀ f : (NumberField.RingOfIntegers K ⧸ Δmin) →ₗ[NumberField.RingOfIntegers K] (NumberField.RingOfIntegers K), f = 0) ∧ Subsingleton (Module.Dual (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin)) ∧ (∀ f : (NumberField.RingOfIntegers K ⧸ Δmin) →ₗ[NumberField.RingOfIntegers K] (NumberField.RingOfIntegers K ⧸ Δmin), ∃ r : (NumberField.RingOfIntegers K ⧸ Δmin), ∀ x : (NumberField.RingOfIntegers K ⧸ Δmin), f x = r * x) ∧ (∀ f : Module.End (NumberField.RingOfIntegers K ⧸ Δmin) (NumberField.RingOfIntegers K ⧸ Δmin), ∃ r : (NumberField.RingOfIntegers K ⧸ Δmin), ∀ x : (NumberField.RingOfIntegers K ⧸ Δmin), f x = r * x) ∧ Nonempty (Module.End (NumberField.RingOfIntegers K ⧸ Δmin) (NumberField.RingOfIntegers K ⧸ Δmin) ≃+* (NumberField.RingOfIntegers K ⧸ Δmin)) ∧ (∀ f g : Module.End (NumberField.RingOfIntegers K ⧸ Δmin) (NumberField.RingOfIntegers K ⧸ Δmin), f.comp g = g.comp f) ∧ (∀ f : (NumberField.RingOfIntegers K ⧸ Δmin) →ₗ[NumberField.RingOfIntegers K] (NumberField.RingOfIntegers K ⧸ Δmin), Function.Injective f ↔ Function.Surjective f) ∧ (∀ f : Module.End (NumberField.RingOfIntegers K ⧸ Δmin) (NumberField.RingOfIntegers K ⧸ Δmin), Function.Injective f ↔ Function.Surjective f) ∧ (∀ f : (NumberField.RingOfIntegers K ⧸ Δmin) →ₗ[NumberField.RingOfIntegers K] (NumberField.RingOfIntegers K ⧸ Δmin), Function.Bijective f ↔ IsUnit (f 1)) ∧ (∀ f : Module.End (NumberField.RingOfIntegers K ⧸ Δmin) (NumberField.RingOfIntegers K ⧸ Δmin), Function.Bijective f ↔ IsUnit (f 1)) ∧ ∀ r : (NumberField.RingOfIntegers K ⧸ Δmin), IsUnit r ↔ ∃ f : Module.End (NumberField.RingOfIntegers K ⧸ Δmin) (NumberField.RingOfIntegers K ⧸ Δmin), Function.Bijective f ∧ f 1 = r) := by
  classical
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
  have hfin : Finite (NumberField.RingOfIntegers K ⧸ Δmin) := Ideal.finiteQuotientOfFreeOfNeBot Δmin hbot
  haveI := hfin
  haveI : IsArtinianRing (NumberField.RingOfIntegers K ⧸ Δmin) := isArtinian_of_finite
  obtain ⟨a, ha, ha0⟩ : ∃ x : NumberField.RingOfIntegers K, x ∈ Δmin ∧ x ≠ 0 := by
    by_contra h
    push_neg at h
    exact hbot (eq_bot_iff.mpr (fun y hy => by simp [h y hy]))
  have hann : ∀ q : (NumberField.RingOfIntegers K ⧸ Δmin), a • q = 0 := by
    intro q
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective Δmin q
    have hay : a * y ∈ Δmin := by
      have hmem := Δmin.smul_mem y ha
      rwa [smul_eq_mul, mul_comm] at hmem
    have hzero : Δmin.mkQ (a * y) = 0 := by
      rw [Submodule.mkQ_apply]
      exact (Submodule.Quotient.mk_eq_zero Δmin).mpr hay
    rw [← map_smul, smul_eq_mul]
    exact hzero
  have hhom : ∀ f : (NumberField.RingOfIntegers K ⧸ Δmin) →ₗ[NumberField.RingOfIntegers K] (NumberField.RingOfIntegers K), f = 0 := by
    intro f
    apply LinearMap.ext
    intro q
    have h1 : a • f q = 0 := by
      rw [← map_smul, hann q, map_zero]
    rcases NoZeroSMulDivisors.eq_zero_or_eq_zero_of_smul_eq_zero h1 with h | h
    · exact absurd h ha0
    · exact h
  have hreprO : ∀ (f : (NumberField.RingOfIntegers K ⧸ Δmin) →ₗ[NumberField.RingOfIntegers K] (NumberField.RingOfIntegers K ⧸ Δmin)) (x : (NumberField.RingOfIntegers K ⧸ Δmin)), f x = f 1 * x := by
    intro f x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : Ideal.Quotient.mk Δmin y = y • (1 : (NumberField.RingOfIntegers K ⧸ Δmin)) := by
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, mul_one]
    nth_rewrite 1 [h1]
    rw [map_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      mul_comm]
  have hreprE : ∀ (f : Module.End (NumberField.RingOfIntegers K ⧸ Δmin) (NumberField.RingOfIntegers K ⧸ Δmin)) (x : (NumberField.RingOfIntegers K ⧸ Δmin)), f x = f 1 * x := by
    intro f x
    have hx : x = x • (1 : (NumberField.RingOfIntegers K ⧸ Δmin)) := by rw [smul_eq_mul, mul_one]
    nth_rewrite 1 [hx]
    rw [map_smul, smul_eq_mul, mul_comm]
  have hunit : ∀ (f : (NumberField.RingOfIntegers K ⧸ Δmin) → (NumberField.RingOfIntegers K ⧸ Δmin)), (∀ x, f x = f 1 * x) →
      (Function.Bijective f ↔ IsUnit (f 1)) := by
    intro f hf
    constructor
    · intro hbij
      obtain ⟨x, hx⟩ := hbij.2 1
      rw [hf x] at hx
      refine ⟨⟨f 1, x, hx, ?_⟩, rfl⟩
      rw [mul_comm]
      exact hx
    · intro hu
      obtain ⟨u, hu⟩ := hu
      refine Function.bijective_iff_has_inverse.mpr
        ⟨fun x => ((u⁻¹ : (NumberField.RingOfIntegers K ⧸ Δmin)ˣ) : (NumberField.RingOfIntegers K ⧸ Δmin)) * x, fun x => ?_, fun x => ?_⟩
      · show ((u⁻¹ : (NumberField.RingOfIntegers K ⧸ Δmin)ˣ) : (NumberField.RingOfIntegers K ⧸ Δmin)) * f x = x
        rw [hf x, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
      · show f (((u⁻¹ : (NumberField.RingOfIntegers K ⧸ Δmin)ˣ) : (NumberField.RingOfIntegers K ⧸ Δmin)) * x) = x
        rw [hf, ← hu, ← mul_assoc, Units.mul_inv, one_mul]
  have hsub : Subsingleton (Module.Dual (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin)) :=
    ⟨fun f g => by rw [hhom f, hhom g]⟩
  let hmul : (NumberField.RingOfIntegers K ⧸ Δmin) → Module.End (NumberField.RingOfIntegers K ⧸ Δmin) (NumberField.RingOfIntegers K ⧸ Δmin) := fun r =>
    { toFun := fun x => r * x,
       map_add' := fun x y => mul_add r x y,
       map_smul' := fun s x => by
         show r * (s • x) = s • (r * x)
         rw [smul_eq_mul, smul_eq_mul]
         ring }
  have hmul_apply : ∀ (r x : (NumberField.RingOfIntegers K ⧸ Δmin)), hmul r x = r * x := fun r x => rfl
  have hequiv : Nonempty (Module.End (NumberField.RingOfIntegers K ⧸ Δmin) (NumberField.RingOfIntegers K ⧸ Δmin) ≃+* (NumberField.RingOfIntegers K ⧸ Δmin)) :=
    ⟨{ toFun := fun f => f 1,
       invFun := hmul,
       left_inv := fun f => by
         apply LinearMap.ext
         intro x
         rw [hmul_apply, hreprE f x],
       right_inv := fun r => by
         show hmul r 1 = r
         rw [hmul_apply, mul_one],
       map_mul' := fun f g => by
         show (f * g) 1 = f 1 * g 1
         rw [Module.End.mul_apply, hreprE f (g 1)],
       map_add' := fun f g => rfl }⟩
  have hcomm : ∀ f g : Module.End (NumberField.RingOfIntegers K ⧸ Δmin) (NumberField.RingOfIntegers K ⧸ Δmin), f.comp g = g.comp f := by
    intro f g
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hreprE f (g x),
      hreprE g (f x), hreprE g x, hreprE f x]
    ring
  exact ⟨hbot, hfin, isArtinian_of_finite,
    fun M _ _ _ f => by
      apply LinearMap.ext
      intro q
      have h1 : a • f q = 0 := by
        rw [← map_smul, hann q, map_zero]
      rcases NoZeroSMulDivisors.eq_zero_or_eq_zero_of_smul_eq_zero h1 with
        h | h
      · exact absurd h ha0
      · exact h,
    hhom, hsub,
    fun f => ⟨f 1, hreprO f⟩, fun f => ⟨f 1, hreprE f⟩, hequiv, hcomm,
    fun f => ⟨fun h => h.bijective_of_finite.2,
      fun h => h.bijective_of_finite.1⟩,
    fun f => ⟨fun h => h.bijective_of_finite.2,
      fun h => h.bijective_of_finite.1⟩,
    fun f => hunit f (hreprO f), fun f => hunit f (hreprE f),
    fun r => ⟨fun hr => ⟨hmul r,
        (hunit (hmul r)
          (fun x => by
            rw [hmul_apply, hmul_apply, mul_one])).mpr
          (by rwa [hmul_apply, mul_one]),
        by rw [hmul_apply, mul_one]⟩,
      fun h => by
        obtain ⟨f, hf, hfr⟩ := h
        rw [← hfr]
        exact (hunit f (hreprE f)).mp hf⟩⟩
