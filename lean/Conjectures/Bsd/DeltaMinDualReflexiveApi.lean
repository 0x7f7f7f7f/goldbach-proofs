import Mathlib

theorem Conjectures.Bsd.DeltaMinDualReflexiveApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ Finite (NumberField.RingOfIntegers K ⧸ Δmin) ∧ Module.Flat (NumberField.RingOfIntegers K) Δmin ∧ Module.Finite (NumberField.RingOfIntegers K) (Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K) ∧ (∀ f : (Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K), ∃! x : K, ∀ y : Δmin, x * algebraMap (NumberField.RingOfIntegers K) K (y : NumberField.RingOfIntegers K) = algebraMap (NumberField.RingOfIntegers K) K (f y)) ∧ (∀ x : K, (∀ y : Δmin, ∃ z : NumberField.RingOfIntegers K, x * algebraMap (NumberField.RingOfIntegers K) K (y : NumberField.RingOfIntegers K) = algebraMap (NumberField.RingOfIntegers K) K z) ↔ ∃! f : (Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K), ∀ y : Δmin, x * algebraMap (NumberField.RingOfIntegers K) K (y : NumberField.RingOfIntegers K) = algebraMap (NumberField.RingOfIntegers K) K (f y)) ∧ (∀ y : Δmin, y ≠ 0 → ∃ f : (Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K), f y ≠ 0) ∧ (∀ y z : Δmin, (∀ f : (Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K), f y = f z) → y = z) ∧ (∀ Φ : (Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K) →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K, ∃! y : Δmin, ∀ f : (Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K), Φ f = f y) ∧ (∃ e : Δmin ≃ₗ[NumberField.RingOfIntegers K] ((Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K) →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K), ∀ (y : Δmin) (f : (Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K)), e y f = f y) ∧ (∀ f : (NumberField.RingOfIntegers K ⧸ Δmin) →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K, f = 0) ∧ (∀ r : NumberField.RingOfIntegers K, (∀ f : (Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K), r • f = 0) ↔ r = 0) ∧ (∀ r : NumberField.RingOfIntegers K, r ≠ 0 → ∀ f : (Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K), r • f = 0 → f = 0) ∧ (∃ a : NumberField.RingOfIntegers K, a ≠ 0 ∧ ∃ ha : a ∈ Δmin, (∀ q : (NumberField.RingOfIntegers K ⧸ Δmin), a • q = 0) ∧ (∀ (f : (Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K)) (y : Δmin), a * f y = (y : NumberField.RingOfIntegers K) * f ⟨a, ha⟩) ∧ (∀ (Φ : (Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K) →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K) (f : (Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K)), a * Φ f = Φ Δmin.subtype * f ⟨a, ha⟩) ∧ (∀ y : Δmin, y ≠ 0 → a • y ≠ 0))) := by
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
  set a0 : Δmin := ⟨a, haI⟩ with ha0def
  have ha0' : a0 ≠ 0 := by
    intro h
    exact ha0 (by simpa [ha0def] using congrArg Subtype.val h)
  have haK : algebraMap (NumberField.RingOfIntegers K) K a ≠ 0 :=
    fun h => ha0 (IsFractionRing.injective (NumberField.RingOfIntegers K) K (by rw [h]; simp))
  have hsmulQ : ∀ c : NumberField.RingOfIntegers K, c ∈ Δmin → ∀ q : (NumberField.RingOfIntegers K ⧸ Δmin), c • q = 0 := by
    intro c hc q
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Δmin.mul_mem_right b hc)
  have hkeyRing : ∀ (f : (Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K)) (x : Δmin),
      a * f x = (x : NumberField.RingOfIntegers K) * f a0 := by
    intro f x
    have h1 : f (a • x) = a • f x := map_smul f a x
    have h2 : f ((x : NumberField.RingOfIntegers K) • a0) = (x : NumberField.RingOfIntegers K) • f a0 := map_smul f (x : NumberField.RingOfIntegers K) a0
    have h3 : a • x = (x : NumberField.RingOfIntegers K) • a0 := by
      ext
      simp only [Submodule.coe_smul, smul_eq_mul, ha0def]
      ring
    rw [h3, h2] at h1
    simpa [smul_eq_mul] using h1.symm
  have hclassDual : ∀ f : (Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K), ∃! x : K,
      ∀ y : Δmin, x * algebraMap (NumberField.RingOfIntegers K) K (y : NumberField.RingOfIntegers K) = algebraMap (NumberField.RingOfIntegers K) K (f y) := by
    intro f
    refine ⟨algebraMap (NumberField.RingOfIntegers K) K (f a0) / algebraMap (NumberField.RingOfIntegers K) K a, fun y => ?_, fun x hx => ?_⟩
    · rw [div_mul_eq_mul_div, div_eq_iff haK]
      have h := congrArg (algebraMap (NumberField.RingOfIntegers K) K) (hkeyRing f y)
      simp only [map_mul] at h
      calc algebraMap (NumberField.RingOfIntegers K) K (f a0) * algebraMap (NumberField.RingOfIntegers K) K (y : NumberField.RingOfIntegers K) = algebraMap (NumberField.RingOfIntegers K) K (y : NumberField.RingOfIntegers K) * algebraMap (NumberField.RingOfIntegers K) K (f a0) := by ring
        _ = algebraMap (NumberField.RingOfIntegers K) K a * algebraMap (NumberField.RingOfIntegers K) K (f y) := h.symm
        _ = algebraMap (NumberField.RingOfIntegers K) K (f y) * algebraMap (NumberField.RingOfIntegers K) K a := by ring
    · have h1 : x * algebraMap (NumberField.RingOfIntegers K) K a = algebraMap (NumberField.RingOfIntegers K) K (f a0) := hx a0
      have h2 : (algebraMap (NumberField.RingOfIntegers K) K (f a0) / algebraMap (NumberField.RingOfIntegers K) K a) * algebraMap (NumberField.RingOfIntegers K) K a = algebraMap (NumberField.RingOfIntegers K) K (f a0) :=
        div_mul_cancel₀ _ haK
      exact mul_right_cancel₀ haK (by rw [h1, h2])
  have hmultDual : ∀ x : K,
      (∀ y : Δmin, ∃ z : NumberField.RingOfIntegers K, x * algebraMap (NumberField.RingOfIntegers K) K (y : NumberField.RingOfIntegers K) = algebraMap (NumberField.RingOfIntegers K) K z) ↔
      ∃! f : (Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K), ∀ y : Δmin, x * algebraMap (NumberField.RingOfIntegers K) K (y : NumberField.RingOfIntegers K) = algebraMap (NumberField.RingOfIntegers K) K (f y) := by
    intro x
    constructor
    · intro hx
      set f : (Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K) :=
        { toFun := fun y => Classical.choose (hx y),
           map_add' := by
             intro y z
             apply IsFractionRing.injective (NumberField.RingOfIntegers K) K
             rw [map_add, ← Classical.choose_spec (hx y),
               ← Classical.choose_spec (hx z),
               ← Classical.choose_spec (hx (y + z))]
             simp [mul_add],
           map_smul' := by
             intro r y
             apply IsFractionRing.injective (NumberField.RingOfIntegers K) K
             show algebraMap (NumberField.RingOfIntegers K) K (Classical.choose (hx (r • y))) =
               algebraMap (NumberField.RingOfIntegers K) K (r * Classical.choose (hx y))
             rw [map_mul, ← Classical.choose_spec (hx (r • y)),
               ← Classical.choose_spec (hx y)]
             simp only [Submodule.coe_smul, smul_eq_mul, map_mul]
             ring } with hfdef
      refine ⟨f, fun y => Classical.choose_spec (hx y), fun g hg => ?_⟩
      apply LinearMap.ext
      intro y
      apply IsFractionRing.injective (NumberField.RingOfIntegers K) K
      rw [← hg y]
      exact Classical.choose_spec (hx y)
    · rintro ⟨f, hf, -⟩ y
      exact ⟨f y, hf y⟩
  have hsep : ∀ y : Δmin, y ≠ 0 → ∃ f : (Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K), f y ≠ 0 := by
    intro y hy
    exact ⟨Δmin.subtype, fun h => hy (Subtype.ext h)⟩
  have hevalinj : ∀ y z : Δmin, (∀ f : (Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K), f y = f z) → y = z := by
    intro y z h
    exact Subtype.ext (h Δmin.subtype)
  have hΦkey : ∀ (Φ : (Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K) →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K) (f : (Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K)),
      a * Φ f = Φ Δmin.subtype * f a0 := by
    intro Φ f
    have hsm : a • f = f a0 • Δmin.subtype := by
      apply LinearMap.ext
      intro y
      show a * f y = f a0 * (y : NumberField.RingOfIntegers K)
      rw [hkeyRing f y, mul_comm]
    have h := congrArg Φ hsm
    simp only [map_smul, smul_eq_mul] at h
    rw [h, mul_comm]
  have hcI : ∀ Φ : (Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K) →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K, Φ Δmin.subtype ∈ Δmin := by
    intro Φ
    set c := Φ Δmin.subtype with hcdef
    have hxc : ∀ x : K,
        (∀ y : Δmin, ∃ z : NumberField.RingOfIntegers K, x * algebraMap (NumberField.RingOfIntegers K) K (y : NumberField.RingOfIntegers K) = algebraMap (NumberField.RingOfIntegers K) K z) →
        ∃ w : NumberField.RingOfIntegers K, x * algebraMap (NumberField.RingOfIntegers K) K c = algebraMap (NumberField.RingOfIntegers K) K w := by
      intro x hx
      obtain ⟨f, hf, -⟩ := (hmultDual x).mp hx
      refine ⟨Φ f, ?_⟩
      apply mul_left_cancel₀ haK
      have h1 := hΦkey Φ f
      have h2 := hf a0
      have h3 : algebraMap (NumberField.RingOfIntegers K) K a * (x * algebraMap (NumberField.RingOfIntegers K) K c) = algebraMap (NumberField.RingOfIntegers K) K c * (algebraMap (NumberField.RingOfIntegers K) K a * x) := by ring
      rw [h3, show algebraMap (NumberField.RingOfIntegers K) K a * x = x * algebraMap (NumberField.RingOfIntegers K) K (a0 : NumberField.RingOfIntegers K) from by simp [ha0def, mul_comm],
        h2, ← map_mul, ← h1]
      simp [map_mul, hcdef]
    have hF : (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)⁻¹ * (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) = 1 :=
      inv_mul_cancel₀ (by simp [hbot])
    have h1mem : (1 : K) ∈ (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)⁻¹ * (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) := by
      rw [hF]
      exact FractionalIdeal.one_mem_one _
    have hC : ∃ w : NumberField.RingOfIntegers K, w ∈ Δmin ∧ (1 : K) * algebraMap (NumberField.RingOfIntegers K) K c = algebraMap (NumberField.RingOfIntegers K) K w := by
      refine FractionalIdeal.mul_induction_on h1mem
        (C := fun z => ∃ w : NumberField.RingOfIntegers K, w ∈ Δmin ∧ z * algebraMap (NumberField.RingOfIntegers K) K c = algebraMap (NumberField.RingOfIntegers K) K w) ?_ ?_
      · intro x hx y hy
        obtain ⟨y', hy'I, hy'eq⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy
        have hx' : ∀ z : Δmin, ∃ w : NumberField.RingOfIntegers K, x * algebraMap (NumberField.RingOfIntegers K) K (z : NumberField.RingOfIntegers K) = algebraMap (NumberField.RingOfIntegers K) K w := by
            intro z
            have hz := (FractionalIdeal.mem_inv_iff (by simp [hbot] :
              (Δmin : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) ≠ 0)).mp hx (algebraMap (NumberField.RingOfIntegers K) K (z : NumberField.RingOfIntegers K))
              ((FractionalIdeal.mem_coeIdeal _).mpr ⟨(z : NumberField.RingOfIntegers K), z.2, rfl⟩)
            obtain ⟨w, hw⟩ := (FractionalIdeal.mem_one_iff _).mp hz
            exact ⟨w, hw.symm⟩
        obtain ⟨w, hw⟩ := hxc x hx'
        refine ⟨y' * w, Δmin.mul_mem_right w hy'I, ?_⟩
        rw [map_mul, ← hw, ← hy'eq]
        ring
      · intro x y hx hy
        obtain ⟨w1, hw1I, hw1⟩ := hx
        obtain ⟨w2, hw2I, hw2⟩ := hy
        have hsum : w1 + w2 ∈ Δmin := by
            have h := Δmin.sum_mem (t := Finset.univ) (f := ![w1, w2]) (by
              intro i _
              fin_cases i <;> simp [hw1I, hw2I]
              )
            simpa [Fin.sum_univ_two] using h
        refine ⟨w1 + w2, hsum, ?_⟩
        rw [map_add, ← hw1, ← hw2]
        ring
    obtain ⟨w, hwI, hw⟩ := hC
    have hc_eq : c = w := by
      apply IsFractionRing.injective (NumberField.RingOfIntegers K) K
      rw [← hw, one_mul]
    rw [hc_eq]
    exact hwI
  have hdouble : ∀ Φ : (Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K) →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K,
      ∃! y : Δmin, ∀ f : (Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K), Φ f = f y := by
    intro Φ
    refine ⟨⟨Φ Δmin.subtype, hcI Φ⟩, fun f => ?_, fun y hy => ?_⟩
    · apply mul_left_cancel₀ ha0
      rw [hΦkey Φ f, hkeyRing f ⟨Φ Δmin.subtype, hcI Φ⟩]
    · have h := hy Δmin.subtype
      apply Subtype.ext
      show (y : NumberField.RingOfIntegers K) = Φ Δmin.subtype
      exact h.symm
  have hevalequiv : ∃ e : Δmin ≃ₗ[NumberField.RingOfIntegers K] ((Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K) →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K),
      ∀ (y : Δmin) (f : (Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K)), e y f = f y := by
    set evalMap : Δmin →ₗ[NumberField.RingOfIntegers K] ((Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K) →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K) :=
      { toFun := fun y =>
          { toFun := fun f => f y,
             map_add' := fun f g => rfl,
             map_smul' := fun r f => rfl },
         map_add' := by
           intro y z
           ext f
           simp,
         map_smul' := by
           intro r y
           ext f
           simp } with hevaldef
    have hinj : Function.Injective evalMap := by
      intro y z h
      apply hevalinj
      intro f
      have h2 := congrFun (congrArg DFunLike.coe h) f
      exact h2
    have hsurj : Function.Surjective evalMap := by
      intro Φ
      obtain ⟨y, hy, -⟩ := hdouble Φ
      refine ⟨y, ?_⟩
      apply LinearMap.ext
      intro f
      exact (hy f).symm
    exact ⟨LinearEquiv.ofBijective evalMap ⟨hinj, hsurj⟩, fun y f => rfl⟩
  have hhomQO : ∀ f : (NumberField.RingOfIntegers K ⧸ Δmin) →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K, f = 0 := by
    intro f
    apply LinearMap.ext
    intro q
    have h : a • f q = 0 := by
      rw [← map_smul, hsmulQ a haI q, map_zero]
    simp only [smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left ha0
  have hfaith : ∀ r : NumberField.RingOfIntegers K, (∀ f : (Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K), r • f = 0) ↔ r = 0 := by
    intro r
    constructor
    · intro hr
      have h := congrFun (congrArg DFunLike.coe (hr Δmin.subtype)) a0
      simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at h
      exact (mul_eq_zero.mp h).resolve_right ha0
    · intro hr f
      rw [hr, zero_smul]
  have htors : ∀ r : NumberField.RingOfIntegers K, r ≠ 0 → ∀ f : (Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K), r • f = 0 → f = 0 := by
    intro r hr f hf
    apply LinearMap.ext
    intro y
    have h := congrFun (congrArg DFunLike.coe hf) y
    simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at h
    exact (mul_eq_zero.mp h).resolve_left hr
  have hakey : ∃ a' : NumberField.RingOfIntegers K, a' ≠ 0 ∧ ∃ ha' : a' ∈ Δmin,
      (∀ q : (NumberField.RingOfIntegers K ⧸ Δmin), a' • q = 0) ∧
      (∀ (f : (Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K)) (y : Δmin), a' * f y = (y : NumberField.RingOfIntegers K) * f ⟨a', ha'⟩) ∧
      (∀ (Φ : (Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K) →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K) (f : (Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K)),
        a' * Φ f = Φ Δmin.subtype * f ⟨a', ha'⟩) ∧
      (∀ y : Δmin, y ≠ 0 → a' • y ≠ 0) := by
    refine ⟨a, ha0, haI, fun q => hsmulQ a haI q, fun f y => hkeyRing f y,
      fun Φ f => hΦkey Φ f, ?_⟩
    intro y hy hay
    apply hy
    have hcoe := congrArg Subtype.val hay
    simp only [Submodule.coe_smul, smul_eq_mul, Submodule.coe_zero] at hcoe
    apply Subtype.ext
    show (y : NumberField.RingOfIntegers K) = ((0 : Δmin) : NumberField.RingOfIntegers K)
    exact (mul_eq_zero.mp hcoe).resolve_left ha0
  exact ⟨hbot, hfin, inferInstance, inferInstance, hclassDual, hmultDual,
    hsep, hevalinj, hdouble, hevalequiv, hhomQO, hfaith, htors, hakey⟩
