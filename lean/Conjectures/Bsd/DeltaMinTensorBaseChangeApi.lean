import Mathlib

open TensorProduct

theorem Conjectures.Bsd.DeltaMinTensorBaseChangeApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ Finite (NumberField.RingOfIntegers K ⧸ Δmin) ∧ Module.Finite (NumberField.RingOfIntegers K) (TensorProduct (NumberField.RingOfIntegers K) Δmin Δmin) ∧ Module.Finite (NumberField.RingOfIntegers K) (TensorProduct (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) (NumberField.RingOfIntegers K ⧸ Δmin)) ∧ Module.Finite (NumberField.RingOfIntegers K) (TensorProduct (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) Δmin) ∧ Module.Flat (NumberField.RingOfIntegers K) (TensorProduct (NumberField.RingOfIntegers K) Δmin Δmin) ∧ (∃ f : TensorProduct (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) (NumberField.RingOfIntegers K ⧸ Δmin) →ₗ[NumberField.RingOfIntegers K] (NumberField.RingOfIntegers K ⧸ Δmin), Function.Bijective f ∧ ∀ x y : (NumberField.RingOfIntegers K ⧸ Δmin), f (TensorProduct.mk (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) (NumberField.RingOfIntegers K ⧸ Δmin) x y) = x * y) ∧ Subsingleton (TensorProduct (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) K) ∧ (∃ f : TensorProduct (NumberField.RingOfIntegers K) Δmin K →ₗ[NumberField.RingOfIntegers K] K, Function.Bijective f ∧ ∀ (x : Δmin) (y : K), f (TensorProduct.mk (NumberField.RingOfIntegers K) Δmin K x y) = algebraMap (NumberField.RingOfIntegers K) K (x : NumberField.RingOfIntegers K) * y) ∧ (∃ f : TensorProduct (NumberField.RingOfIntegers K) Δmin Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K, Function.Injective f ∧ LinearMap.range f = Δmin ^ 2 ∧ ∀ x y : Δmin, f (TensorProduct.mk (NumberField.RingOfIntegers K) Δmin Δmin x y) = (x : NumberField.RingOfIntegers K) * (y : NumberField.RingOfIntegers K)) ∧ (∀ t : TensorProduct (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) Δmin, ∃ x : Δmin, t = TensorProduct.mk (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) Δmin (1 : (NumberField.RingOfIntegers K ⧸ Δmin)) x) ∧ (∀ t : TensorProduct (NumberField.RingOfIntegers K) Δmin (NumberField.RingOfIntegers K ⧸ Δmin), ∃ x : Δmin, t = TensorProduct.mk (NumberField.RingOfIntegers K) Δmin (NumberField.RingOfIntegers K ⧸ Δmin) x (1 : (NumberField.RingOfIntegers K ⧸ Δmin))) ∧ (∀ t : TensorProduct (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) Δmin, ∃ c : NumberField.RingOfIntegers K, c ≠ 0 ∧ c • t = 0) ∧ (∀ f : TensorProduct (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) (NumberField.RingOfIntegers K ⧸ Δmin) →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K, f = 0) ∧ (∃ x : Δmin, x ≠ 0 ∧ ∀ t : TensorProduct (NumberField.RingOfIntegers K) Δmin K, ∃ z : K, t = TensorProduct.mk (NumberField.RingOfIntegers K) Δmin K x z) ∧ (Subsingleton (TensorProduct (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) (NumberField.RingOfIntegers K ⧸ Δmin)) ↔ Δmin = ⊤)) := by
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
  haveI : Fact (Δmin ≠ ⊥) := ⟨hbot⟩
  have hfin : Finite (NumberField.RingOfIntegers K ⧸ Δmin) := Ideal.finiteQuotientOfFreeOfNeBot Δmin hbot
  obtain ⟨a, haI, ha0⟩ : ∃ a : NumberField.RingOfIntegers K, a ∈ Δmin ∧ a ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hbot
    rw [eq_bot_iff]
    intro x hx
    rw [hcon x hx]
    exact Submodule.zero_mem _
  have haK : algebraMap (NumberField.RingOfIntegers K) K a ≠ 0 :=
    fun h => ha0 (IsFractionRing.injective (NumberField.RingOfIntegers K) K (by rw [h]; simp))
  have hsmul : ∀ x : (NumberField.RingOfIntegers K ⧸ Δmin), a • x = 0 := by
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Δmin.mul_mem_right b haI)
  have hqq : ∃ f : (NumberField.RingOfIntegers K ⧸ Δmin) ⊗[NumberField.RingOfIntegers K] (NumberField.RingOfIntegers K ⧸ Δmin) →ₗ[NumberField.RingOfIntegers K] (NumberField.RingOfIntegers K ⧸ Δmin), Function.Bijective f ∧
      ∀ x y : (NumberField.RingOfIntegers K ⧸ Δmin), f (x ⊗ₜ[NumberField.RingOfIntegers K] y) = x * y := by
    refine ⟨TensorProduct.lift (LinearMap.mul (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin)), ?_, fun x y => by simp⟩
    have hleft : ∀ t : (NumberField.RingOfIntegers K ⧸ Δmin) ⊗[NumberField.RingOfIntegers K] (NumberField.RingOfIntegers K ⧸ Δmin),
        (TensorProduct.mk (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) (NumberField.RingOfIntegers K ⧸ Δmin)).flip 1
          (TensorProduct.lift (LinearMap.mul (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin)) t) = t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hy : Ideal.Quotient.mk Δmin s = s • (1 : (NumberField.RingOfIntegers K ⧸ Δmin)) := by
          rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, mul_one]
        rw [hy]
        simp only [TensorProduct.lift.tmul, LinearMap.flip_apply,
          TensorProduct.mk_apply]
        show (x * (s • (1 : (NumberField.RingOfIntegers K ⧸ Δmin)))) ⊗ₜ[NumberField.RingOfIntegers K] (1 : (NumberField.RingOfIntegers K ⧸ Δmin)) = x ⊗ₜ[NumberField.RingOfIntegers K] (s • (1 : (NumberField.RingOfIntegers K ⧸ Δmin)))
        have hxs : x * (s • (1 : (NumberField.RingOfIntegers K ⧸ Δmin))) = s • x := by
          simp [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, mul_comm]
        rw [hxs]
        exact TensorProduct.smul_tmul s x 1
      | add x y hx hy => simp only [map_add, hx, hy]
    have hright : ∀ q : (NumberField.RingOfIntegers K ⧸ Δmin),
        TensorProduct.lift (LinearMap.mul (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin))
          ((TensorProduct.mk (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) (NumberField.RingOfIntegers K ⧸ Δmin)).flip 1 q) = q := by
      intro q
      simp
    exact ⟨(Function.LeftInverse.injective hleft),
      (Function.RightInverse.surjective hright)⟩
  have hqk : Subsingleton ((NumberField.RingOfIntegers K ⧸ Δmin) ⊗[NumberField.RingOfIntegers K] K) := by
    constructor
    intro t u
    have hz : ∀ t : (NumberField.RingOfIntegers K ⧸ Δmin) ⊗[NumberField.RingOfIntegers K] K, t = 0 := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => rfl
      | tmul x y =>
        have hy : y = a • ((algebraMap (NumberField.RingOfIntegers K) K a)⁻¹ * y) := by
          rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ haK, one_mul]
        rw [hy, ← TensorProduct.smul_tmul, hsmul x]
        simp
      | add x y hx hy => simp [hx, hy]
    rw [hz t, hz u]
  have hik : ∃ f : Δmin ⊗[NumberField.RingOfIntegers K] K →ₗ[NumberField.RingOfIntegers K] K, Function.Bijective f ∧
      ∀ (x : Δmin) (y : K), f (x ⊗ₜ[NumberField.RingOfIntegers K] y) = algebraMap (NumberField.RingOfIntegers K) K (x : NumberField.RingOfIntegers K) * y := by
    set f := TensorProduct.lift ((LinearMap.mul (NumberField.RingOfIntegers K) K).comp
      ((Algebra.linearMap (NumberField.RingOfIntegers K) K).comp Δmin.subtype)) with hf
    set g : K →ₗ[NumberField.RingOfIntegers K] Δmin ⊗[NumberField.RingOfIntegers K] K :=
      (TensorProduct.mk (NumberField.RingOfIntegers K) Δmin K ⟨a, haI⟩).comp
        ((LinearMap.mul (NumberField.RingOfIntegers K) K) (algebraMap (NumberField.RingOfIntegers K) K a)⁻¹) with hg
    have hfpure : ∀ (x : Δmin) (y : K),
        f (x ⊗ₜ[NumberField.RingOfIntegers K] y) = algebraMap (NumberField.RingOfIntegers K) K (x : NumberField.RingOfIntegers K) * y := fun x y => by simp [hf]
    have hgpure : ∀ y : K, g y = ⟨a, haI⟩ ⊗ₜ[NumberField.RingOfIntegers K] ((algebraMap (NumberField.RingOfIntegers K) K a)⁻¹ * y) :=
      fun y => by simp [hg]
    have hleft : ∀ t : Δmin ⊗[NumberField.RingOfIntegers K] K, g (f t) = t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        rw [hfpure, hgpure]
        have hz : (algebraMap (NumberField.RingOfIntegers K) K a)⁻¹ * (algebraMap (NumberField.RingOfIntegers K) K (x : NumberField.RingOfIntegers K) * y)
            = (x : NumberField.RingOfIntegers K) • ((algebraMap (NumberField.RingOfIntegers K) K a)⁻¹ * y) := by
          rw [Algebra.smul_def]
          field_simp
        have hy : y = a • ((algebraMap (NumberField.RingOfIntegers K) K a)⁻¹ * y) := by
          rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ haK, one_mul]
        rw [hz, ← TensorProduct.smul_tmul]
        conv_rhs => rw [hy, ← TensorProduct.smul_tmul]
        congr 1
        ext
        simp
        ring
      | add x y hx hy => simp only [map_add, hx, hy]
    have hright : ∀ y : K, f (g y) = y := by
      intro y
      rw [hgpure, hfpure]
      simp only [Subtype.coe_mk]
      rw [← mul_assoc, mul_inv_cancel₀ haK, one_mul]
    exact ⟨f, ⟨Function.LeftInverse.injective hleft,
      Function.RightInverse.surjective hright⟩, hfpure⟩
  have hii : ∃ f : Δmin ⊗[NumberField.RingOfIntegers K] Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K, Function.Injective f ∧
      LinearMap.range f = Δmin ^ 2 ∧
      ∀ x y : Δmin, f (x ⊗ₜ[NumberField.RingOfIntegers K] y) = (x : NumberField.RingOfIntegers K) * (y : NumberField.RingOfIntegers K) := by
    set f := TensorProduct.lift ((LinearMap.mul (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K)).compl₁₂ Δmin.subtype Δmin.subtype) with hf
    have hfpure : ∀ x y : Δmin, f (x ⊗ₜ[NumberField.RingOfIntegers K] y) = (x : NumberField.RingOfIntegers K) * (y : NumberField.RingOfIntegers K) :=
      fun x y => by simp [hf]
    have hfact : ∀ t : Δmin ⊗[NumberField.RingOfIntegers K] Δmin,
        f t = ((TensorProduct.lid (NumberField.RingOfIntegers K) Δmin
          (LinearMap.rTensor Δmin Δmin.subtype t)) : NumberField.RingOfIntegers K) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        rw [hfpure]
        simp [LinearMap.rTensor]
      | add x y hx hy => simp [hx, hy]
    have hinj : Function.Injective f := by
      intro s t hst
      have h1 : TensorProduct.lid (NumberField.RingOfIntegers K) Δmin (LinearMap.rTensor Δmin Δmin.subtype s)
          = TensorProduct.lid (NumberField.RingOfIntegers K) Δmin (LinearMap.rTensor Δmin Δmin.subtype t) := by
        apply Subtype.ext
        rw [← hfact s, ← hfact t]
        exact hst
      have h2 := (TensorProduct.lid (NumberField.RingOfIntegers K) Δmin).injective h1
      exact Module.Flat.rTensor_preserves_injective_linearMap Δmin.subtype
        (fun x y h => Subtype.ext h) h2
    have hrange : LinearMap.range f = Δmin ^ 2 := by
      apply le_antisymm
      · rintro z ⟨t, rfl⟩
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul x y =>
          rw [hfpure, pow_two]
          exact Ideal.mul_mem_mul x.2 y.2
        | add x y hx hy =>
          rw [map_add]
          have h : f x + f y ∈ Δmin ^ 2 ⊔ Δmin ^ 2 :=
            Submodule.mem_sup.mpr ⟨f x, hx, f y, hy, rfl⟩
          simpa using h
      · rw [pow_two, Ideal.mul_le]
        intro r hr s hs
        exact LinearMap.mem_range.mpr ⟨⟨r, hr⟩ ⊗ₜ[NumberField.RingOfIntegers K] ⟨s, hs⟩, hfpure ⟨r, hr⟩ ⟨s, hs⟩⟩
    exact ⟨f, hinj, hrange, hfpure⟩
  have hgen1 : ∀ t : (NumberField.RingOfIntegers K ⧸ Δmin) ⊗[NumberField.RingOfIntegers K] Δmin, ∃ x : Δmin, t = (1 : (NumberField.RingOfIntegers K ⧸ Δmin)) ⊗ₜ[NumberField.RingOfIntegers K] x := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul q x =>
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
      refine ⟨s • x, ?_⟩
      have hq : Ideal.Quotient.mk Δmin s = s • (1 : (NumberField.RingOfIntegers K ⧸ Δmin)) := by
        rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, mul_one]
      rw [hq]
      exact TensorProduct.smul_tmul s 1 x
    | add x y hx hy =>
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      exact ⟨u + v, by rw [TensorProduct.tmul_add]⟩
  have hgen2 : ∀ t : Δmin ⊗[NumberField.RingOfIntegers K] (NumberField.RingOfIntegers K ⧸ Δmin), ∃ x : Δmin, t = x ⊗ₜ[NumberField.RingOfIntegers K] (1 : (NumberField.RingOfIntegers K ⧸ Δmin)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul x q =>
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
      refine ⟨s • x, ?_⟩
      have hq : Ideal.Quotient.mk Δmin s = s • (1 : (NumberField.RingOfIntegers K ⧸ Δmin)) := by
        rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, mul_one]
      rw [hq]
      exact (TensorProduct.smul_tmul s x 1).symm
    | add x y hx hy =>
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      exact ⟨u + v, (map_add ((TensorProduct.mk (NumberField.RingOfIntegers K) Δmin (NumberField.RingOfIntegers K ⧸ Δmin)).flip 1) u v).symm⟩
  have htors : ∀ t : (NumberField.RingOfIntegers K ⧸ Δmin) ⊗[NumberField.RingOfIntegers K] Δmin, ∃ c : NumberField.RingOfIntegers K, c ≠ 0 ∧ c • t = 0 := by
    intro t
    obtain ⟨x, rfl⟩ := hgen1 t
    refine ⟨a, ha0, ?_⟩
    rw [TensorProduct.smul_tmul', hsmul]
    simp
  have hhom : ∀ f : (NumberField.RingOfIntegers K ⧸ Δmin) ⊗[NumberField.RingOfIntegers K] (NumberField.RingOfIntegers K ⧸ Δmin) →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K, f = 0 := by
    intro f
    have hat : ∀ t : (NumberField.RingOfIntegers K ⧸ Δmin) ⊗[NumberField.RingOfIntegers K] (NumberField.RingOfIntegers K ⧸ Δmin), a • t = 0 := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        rw [TensorProduct.smul_tmul', hsmul x]
        simp
      | add x y hx hy => simp [hx, hy]
    apply LinearMap.ext
    intro t
    have h1 : a • f t = 0 := by
      rw [← map_smul, hat t, map_zero]
    have h2 : a * f t = 0 := by simpa using h1
    rw [LinearMap.zero_apply]
    exact (mul_eq_zero.mp h2).resolve_left ha0
  have hgenK : ∃ x : Δmin, x ≠ 0 ∧ ∀ t : Δmin ⊗[NumberField.RingOfIntegers K] K, ∃ z : K, t = x ⊗ₜ[NumberField.RingOfIntegers K] z := by
    refine ⟨⟨a, haI⟩, ?_, ?_⟩
    · intro hxa
      exact ha0 (by simpa using congrArg Subtype.val hxa)
    · intro t
      induction t using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | tmul x y =>
        refine ⟨(algebraMap (NumberField.RingOfIntegers K) K a)⁻¹ * (algebraMap (NumberField.RingOfIntegers K) K (x : NumberField.RingOfIntegers K) * y), ?_⟩
        have hz : (algebraMap (NumberField.RingOfIntegers K) K a)⁻¹ * (algebraMap (NumberField.RingOfIntegers K) K (x : NumberField.RingOfIntegers K) * y)
            = (x : NumberField.RingOfIntegers K) • ((algebraMap (NumberField.RingOfIntegers K) K a)⁻¹ * y) := by
          rw [Algebra.smul_def]
          field_simp
        have hy : y = a • ((algebraMap (NumberField.RingOfIntegers K) K a)⁻¹ * y) := by
          rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ haK, one_mul]
        rw [hz, ← TensorProduct.smul_tmul]
        conv_lhs => rw [hy, ← TensorProduct.smul_tmul]
        congr 1
        ext
        simp
        ring
      | add x y hx hy =>
        obtain ⟨u, rfl⟩ := hx
        obtain ⟨v, rfl⟩ := hy
        exact ⟨u + v, by rw [TensorProduct.tmul_add]⟩
  have hsubsing : Subsingleton ((NumberField.RingOfIntegers K ⧸ Δmin) ⊗[NumberField.RingOfIntegers K] (NumberField.RingOfIntegers K ⧸ Δmin)) ↔ Δmin = ⊤ := by
    obtain ⟨g, hg, hgpure⟩ := hqq
    constructor
    · intro hsub
      haveI := hsub
      rw [Ideal.eq_top_iff_one]
      have h1 : g ((1 : (NumberField.RingOfIntegers K ⧸ Δmin)) ⊗ₜ[NumberField.RingOfIntegers K] (1 : (NumberField.RingOfIntegers K ⧸ Δmin))) = 0 := by
        have h2 : (1 : (NumberField.RingOfIntegers K ⧸ Δmin)) ⊗ₜ[NumberField.RingOfIntegers K] (1 : (NumberField.RingOfIntegers K ⧸ Δmin)) = 0 := Subsingleton.elim _ _
        rw [h2, map_zero]
      rw [hgpure, mul_one] at h1
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    · intro htop
      constructor
      intro t u
      have hq0 : ∀ q : (NumberField.RingOfIntegers K ⧸ Δmin), q = 0 := by
        intro q
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [htop]; exact trivial)
      exact hg.1 (by rw [hq0 (g t), hq0 (g u)])
  exact ⟨hbot, hfin, inferInstance, inferInstance, inferInstance,
    inferInstance, hqq, hqk, hik, hii, hgen1, hgen2, htors, hhom, hgenK,
    hsubsing⟩
