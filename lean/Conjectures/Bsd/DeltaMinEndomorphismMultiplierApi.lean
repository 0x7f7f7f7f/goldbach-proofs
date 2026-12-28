import Mathlib

theorem Conjectures.Bsd.DeltaMinEndomorphismMultiplierApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ Finite (NumberField.RingOfIntegers K ⧸ Δmin) ∧ (∀ f : Δmin →ₗ[NumberField.RingOfIntegers K] Δmin, ∃! r : NumberField.RingOfIntegers K, ∀ x : Δmin, f x = r • x) ∧ (∀ x : K, (∀ y : Δmin, ∃ z : Δmin, x * algebraMap (NumberField.RingOfIntegers K) K (y : NumberField.RingOfIntegers K) = algebraMap (NumberField.RingOfIntegers K) K (z : NumberField.RingOfIntegers K)) ↔ ∃ r : NumberField.RingOfIntegers K, x = algebraMap (NumberField.RingOfIntegers K) K r) ∧ (∀ f : (NumberField.RingOfIntegers K ⧸ Δmin) →ₗ[NumberField.RingOfIntegers K] Δmin, f = 0) ∧ (∀ f : (NumberField.RingOfIntegers K) →ₗ[NumberField.RingOfIntegers K] Δmin, ∃! y : Δmin, ∀ r : NumberField.RingOfIntegers K, f r = r • y) ∧ (∀ f : (NumberField.RingOfIntegers K) →ₗ[NumberField.RingOfIntegers K] (NumberField.RingOfIntegers K ⧸ Δmin), ∃! q : (NumberField.RingOfIntegers K ⧸ Δmin), ∀ r : NumberField.RingOfIntegers K, f r = r • q) ∧ (∀ f g : Δmin →ₗ[NumberField.RingOfIntegers K] Δmin, f.comp g = g.comp f) ∧ (∀ f : Δmin →ₗ[NumberField.RingOfIntegers K] Δmin, Function.Injective f ↔ ∃ r : NumberField.RingOfIntegers K, r ≠ 0 ∧ ∀ x : Δmin, f x = r • x) ∧ (∀ f : Δmin →ₗ[NumberField.RingOfIntegers K] Δmin, Function.Surjective f ↔ ∃ r : NumberField.RingOfIntegers K, IsUnit r ∧ ∀ x : Δmin, f x = r • x) ∧ (∀ f : Δmin →ₗ[NumberField.RingOfIntegers K] Δmin, Function.Bijective f ↔ ∃ r : NumberField.RingOfIntegers K, IsUnit r ∧ ∀ x : Δmin, f x = r • x) ∧ (∀ r s : NumberField.RingOfIntegers K, (∀ x : Δmin, r • x = s • x) → r = s) ∧ (∃ a : NumberField.RingOfIntegers K, a ≠ 0 ∧ ∃ ha : a ∈ Δmin, (∀ q : (NumberField.RingOfIntegers K ⧸ Δmin), a • q = 0) ∧ (∀ f : Δmin →ₗ[NumberField.RingOfIntegers K] Δmin, ∃ r : NumberField.RingOfIntegers K, f ⟨a, ha⟩ = r • ⟨a, ha⟩ ∧ ∀ x : Δmin, (x : NumberField.RingOfIntegers K) * (f ⟨a, ha⟩ : NumberField.RingOfIntegers K) = a * (f x : NumberField.RingOfIntegers K)) ∧ (∀ f : Δmin →ₗ[NumberField.RingOfIntegers K] (NumberField.RingOfIntegers K), ∃ r : NumberField.RingOfIntegers K, ∀ x : Δmin, a * f x = r * (x : NumberField.RingOfIntegers K)) ∧ (∀ f : Δmin →ₗ[NumberField.RingOfIntegers K] (NumberField.RingOfIntegers K ⧸ Δmin), ∀ x : Δmin, a • f x = 0) ∧ (∀ x : Δmin, x ≠ 0 → a • x ≠ 0))) := by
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
  have hkeyΔ : ∀ (f : Δmin →ₗ[NumberField.RingOfIntegers K] Δmin) (x : Δmin),
      a • f x = (x : NumberField.RingOfIntegers K) • f a0 := by
    intro f x
    have h1 : f (a • x) = a • f x := map_smul f a x
    have h2 : f ((x : NumberField.RingOfIntegers K) • a0) = (x : NumberField.RingOfIntegers K) • f a0 := map_smul f (x : NumberField.RingOfIntegers K) a0
    have h3 : a • x = (x : NumberField.RingOfIntegers K) • a0 := by
      ext
      simp only [Submodule.coe_smul, smul_eq_mul, ha0def]
      ring
    rw [h3] at h1
    rw [← h1, h2]
  have hkeyRing : ∀ (f : Δmin →ₗ[NumberField.RingOfIntegers K] (NumberField.RingOfIntegers K)) (x : Δmin),
      a • f x = (x : NumberField.RingOfIntegers K) • f a0 := by
    intro f x
    have h1 : f (a • x) = a • f x := map_smul f a x
    have h2 : f ((x : NumberField.RingOfIntegers K) • a0) = (x : NumberField.RingOfIntegers K) • f a0 := map_smul f (x : NumberField.RingOfIntegers K) a0
    have h3 : a • x = (x : NumberField.RingOfIntegers K) • a0 := by
      ext
      simp only [Submodule.coe_smul, smul_eq_mul, ha0def]
      ring
    rw [h3] at h1
    rw [← h1, h2]
  have hkeyQ : ∀ (f : Δmin →ₗ[NumberField.RingOfIntegers K] (NumberField.RingOfIntegers K ⧸ Δmin)) (x : Δmin),
      a • f x = (x : NumberField.RingOfIntegers K) • f a0 := by
    intro f x
    have h1 : f (a • x) = a • f x := map_smul f a x
    have h2 : f ((x : NumberField.RingOfIntegers K) • a0) = (x : NumberField.RingOfIntegers K) • f a0 := map_smul f (x : NumberField.RingOfIntegers K) a0
    have h3 : a • x = (x : NumberField.RingOfIntegers K) • a0 := by
      ext
      simp only [Submodule.coe_smul, smul_eq_mul, ha0def]
      ring
    rw [h3] at h1
    rw [← h1, h2]
  have hmult : ∀ x : K,
      (∀ y : Δmin, ∃ z : Δmin, x * algebraMap (NumberField.RingOfIntegers K) K (y : NumberField.RingOfIntegers K) = algebraMap (NumberField.RingOfIntegers K) K (z : NumberField.RingOfIntegers K)) →
      ∃ r : NumberField.RingOfIntegers K, x = algebraMap (NumberField.RingOfIntegers K) K r := by
    intro x hx
    set M : Submodule (NumberField.RingOfIntegers K) K := Submodule.map (Algebra.linearMap (NumberField.RingOfIntegers K) K) Δmin with hMdef
    have hMfg : M.FG := (IsNoetherian.noetherian Δmin).map (Algebra.linearMap (NumberField.RingOfIntegers K) K)
    have hxM : ∀ y ∈ M, x • y ∈ M := by
      intro y hy
      obtain ⟨b, hb, rfl⟩ := hy
      obtain ⟨z, hz⟩ := hx ⟨b, hb⟩
      refine ⟨(z : NumberField.RingOfIntegers K), z.2, ?_⟩
      show algebraMap (NumberField.RingOfIntegers K) K (z : NumberField.RingOfIntegers K) = x • algebraMap (NumberField.RingOfIntegers K) K b
      rw [smul_eq_mul, ← hz]
    have hMne : M ≠ ⊥ := by
      intro hbotM
      have hmem : algebraMap (NumberField.RingOfIntegers K) K a ∈ (⊥ : Submodule (NumberField.RingOfIntegers K) K) := hbotM ▸ ⟨a, haI, rfl⟩
      exact haK (by simpa using hmem)
    have hint : IsIntegral (NumberField.RingOfIntegers K) x :=
      isIntegral_of_smul_mem_submodule M hMne hMfg x hxM
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    exact ⟨r, hr.symm⟩
  have hclass : ∀ f : Δmin →ₗ[NumberField.RingOfIntegers K] Δmin, ∃! r : NumberField.RingOfIntegers K, ∀ x : Δmin, f x = r • x := by
    intro f
    have hkeyO : ∀ x : Δmin, a * (f x : NumberField.RingOfIntegers K) = (x : NumberField.RingOfIntegers K) * (f a0 : NumberField.RingOfIntegers K) := by
      intro x
      have h := hkeyΔ f x
      have hcoe := congrArg Subtype.val h
      simpa only [Submodule.coe_smul, smul_eq_mul] using hcoe
    obtain ⟨r, hr⟩ := hmult (algebraMap (NumberField.RingOfIntegers K) K (f a0 : NumberField.RingOfIntegers K) / algebraMap (NumberField.RingOfIntegers K) K a) (by
      intro y
      refine ⟨f y, ?_⟩
      rw [div_mul_eq_mul_div, div_eq_iff haK]
      have h := congrArg (algebraMap (NumberField.RingOfIntegers K) K) (hkeyO y)
      simp only [map_mul] at h
      rw [mul_comm (algebraMap (NumberField.RingOfIntegers K) K (f a0 : NumberField.RingOfIntegers K)) (algebraMap (NumberField.RingOfIntegers K) K (y : NumberField.RingOfIntegers K))]
      rw [← h]
      ring)
    have hfa : (f a0 : NumberField.RingOfIntegers K) = r * a := by
      apply IsFractionRing.injective (NumberField.RingOfIntegers K) K
      rw [map_mul, ← hr]
      field_simp
    have hrx : ∀ x : Δmin, f x = r • x := by
      intro x
      apply Subtype.ext
      show (f x : NumberField.RingOfIntegers K) = ((r • x : Δmin) : NumberField.RingOfIntegers K)
      rw [show ((r • x : Δmin) : NumberField.RingOfIntegers K) = r * (x : NumberField.RingOfIntegers K) from rfl]
      apply mul_left_cancel₀ ha0
      calc a * (f x : NumberField.RingOfIntegers K) = (x : NumberField.RingOfIntegers K) * (f a0 : NumberField.RingOfIntegers K) := hkeyO x
        _ = (x : NumberField.RingOfIntegers K) * (r * a) := by rw [hfa]
        _ = a * (r * (x : NumberField.RingOfIntegers K)) := by ring
    refine ⟨r, hrx, ?_⟩
    intro s hs
    have h := hs a0
    rw [hrx a0] at h
    have hcoe := congrArg Subtype.val h
    simp only [Submodule.coe_smul, smul_eq_mul] at hcoe
    show s = r
    exact mul_right_cancel₀ ha0 hcoe.symm
  have hmultiff : ∀ x : K,
      (∀ y : Δmin, ∃ z : Δmin, x * algebraMap (NumberField.RingOfIntegers K) K (y : NumberField.RingOfIntegers K) = algebraMap (NumberField.RingOfIntegers K) K (z : NumberField.RingOfIntegers K)) ↔
      ∃ r : NumberField.RingOfIntegers K, x = algebraMap (NumberField.RingOfIntegers K) K r := by
    intro x
    constructor
    · exact hmult x
    · rintro ⟨r, rfl⟩ y
      refine ⟨r • y, ?_⟩
      show algebraMap (NumberField.RingOfIntegers K) K r * algebraMap (NumberField.RingOfIntegers K) K (y : NumberField.RingOfIntegers K) = algebraMap (NumberField.RingOfIntegers K) K ((r • y : Δmin) : NumberField.RingOfIntegers K)
      rw [show ((r • y : Δmin) : NumberField.RingOfIntegers K) = r * (y : NumberField.RingOfIntegers K) from rfl, map_mul, mul_comm]
  have hhomQ : ∀ f : (NumberField.RingOfIntegers K ⧸ Δmin) →ₗ[NumberField.RingOfIntegers K] Δmin, f = 0 := by
    intro f
    apply LinearMap.ext
    intro q
    have h : a • f q = 0 := by
      rw [← map_smul, hsmulQ a haI q, map_zero]
    have hcoe := congrArg Subtype.val h
    simp only [Submodule.coe_smul, smul_eq_mul, Submodule.coe_zero] at hcoe
    have hval : (f q : NumberField.RingOfIntegers K) = 0 := (mul_eq_zero.mp hcoe).resolve_left ha0
    ext
    rw [hval]
    rfl
  have hevalΔ : ∀ f : (NumberField.RingOfIntegers K) →ₗ[NumberField.RingOfIntegers K] Δmin, ∃! y : Δmin, ∀ r : NumberField.RingOfIntegers K, f r = r • y := by
    intro f
    refine ⟨f 1, fun r => ?_, fun y hy => ?_⟩
    · have h : f r = f (r • (1 : NumberField.RingOfIntegers K)) := by simp
      rw [h, map_smul]
    · have h := hy 1
      simpa using h.symm
  have hevalQ : ∀ f : (NumberField.RingOfIntegers K) →ₗ[NumberField.RingOfIntegers K] (NumberField.RingOfIntegers K ⧸ Δmin), ∃! q : (NumberField.RingOfIntegers K ⧸ Δmin), ∀ r : NumberField.RingOfIntegers K, f r = r • q := by
    intro f
    refine ⟨f 1, fun r => ?_, fun q hq => ?_⟩
    · have h : f r = f (r • (1 : NumberField.RingOfIntegers K)) := by simp
      rw [h, map_smul]
    · have h := hq 1
      simpa using h.symm
  have hcomm : ∀ f g : Δmin →ₗ[NumberField.RingOfIntegers K] Δmin, f.comp g = g.comp f := by
    intro f g
    obtain ⟨r, hr, -⟩ := hclass f
    obtain ⟨s, hs, -⟩ := hclass g
    apply LinearMap.ext
    intro x
    show f (g x) = g (f x)
    rw [hs x, map_smul, hr x, map_smul, hs x, smul_smul, smul_smul,
      mul_comm s r]
  have hinj : ∀ f : Δmin →ₗ[NumberField.RingOfIntegers K] Δmin, Function.Injective f ↔
      ∃ r : NumberField.RingOfIntegers K, r ≠ 0 ∧ ∀ x : Δmin, f x = r • x := by
    intro f
    constructor
    · intro hf
      obtain ⟨r, hr, -⟩ := hclass f
      refine ⟨r, ?_, hr⟩
      intro hr0
      apply ha0'
      apply hf
      rw [hr a0, hr0]
      simp
    · rintro ⟨r, hr0, hr⟩ x y hxy
      rw [hr x, hr y] at hxy
      have hcoe := congrArg Subtype.val hxy
      simp only [Submodule.coe_smul, smul_eq_mul] at hcoe
      apply Subtype.ext
      show (x : NumberField.RingOfIntegers K) = (y : NumberField.RingOfIntegers K)
      exact mul_left_cancel₀ hr0 hcoe
  have hsurj : ∀ f : Δmin →ₗ[NumberField.RingOfIntegers K] Δmin, Function.Surjective f ↔
      ∃ r : NumberField.RingOfIntegers K, IsUnit r ∧ ∀ x : Δmin, f x = r • x := by
    intro f
    constructor
    · intro hf
      obtain ⟨r, hr, -⟩ := hclass f
      refine ⟨r, ?_, hr⟩
      by_cases hr0 : r = 0
      · exfalso
        obtain ⟨z, hz⟩ := hf a0
        rw [hr z, hr0, zero_smul] at hz
        exact ha0' hz.symm
      · have hrK : algebraMap (NumberField.RingOfIntegers K) K r ≠ 0 :=
          fun h => hr0 (IsFractionRing.injective (NumberField.RingOfIntegers K) K (by rw [h]; simp))
        obtain ⟨s, hs⟩ := hmult ((algebraMap (NumberField.RingOfIntegers K) K r)⁻¹) (by
          intro y
          obtain ⟨z, hz⟩ := hf y
          rw [hr z] at hz
          refine ⟨z, ?_⟩
          have hcoe : r * (z : NumberField.RingOfIntegers K) = (y : NumberField.RingOfIntegers K) := by
            have h2 := congrArg Subtype.val hz
            simpa using h2
          have h3 := congrArg (algebraMap (NumberField.RingOfIntegers K) K) hcoe
          simp only [map_mul] at h3
          apply mul_left_cancel₀ hrK
          rw [← mul_assoc, mul_inv_cancel₀ hrK, one_mul, ← h3])
        have hrs : r * s = 1 := by
          apply IsFractionRing.injective (NumberField.RingOfIntegers K) K
          rw [map_mul, map_one, ← hs]
          exact mul_inv_cancel₀ hrK
        exact ⟨⟨r, s, hrs, by rw [mul_comm]; exact hrs⟩, rfl⟩
    · rintro ⟨r, ⟨u, rfl⟩, hr⟩ y
      refine ⟨((u⁻¹ : (NumberField.RingOfIntegers K)ˣ) : NumberField.RingOfIntegers K) • y, ?_⟩
      rw [hr, smul_smul]
      have h : ((u : NumberField.RingOfIntegers K)) * (((u⁻¹ : (NumberField.RingOfIntegers K)ˣ)) : NumberField.RingOfIntegers K) = 1 := by
        simp [← Units.val_mul]
      rw [h, one_smul]
  have hbij : ∀ f : Δmin →ₗ[NumberField.RingOfIntegers K] Δmin, Function.Bijective f ↔
      ∃ r : NumberField.RingOfIntegers K, IsUnit r ∧ ∀ x : Δmin, f x = r • x := by
    intro f
    constructor
    · intro hf
      exact (hsurj f).mp hf.2
    · intro h
      obtain ⟨r, hrunit, hr⟩ := h
      constructor
      · exact (hinj f).mpr ⟨r, hrunit.ne_zero, hr⟩
      · exact (hsurj f).mpr ⟨r, hrunit, hr⟩
  have hscalar : ∀ r s : NumberField.RingOfIntegers K, (∀ x : Δmin, r • x = s • x) → r = s := by
    intro r s h
    have hcoe := congrArg Subtype.val (h a0)
    simp only [Submodule.coe_smul, smul_eq_mul] at hcoe
    exact mul_right_cancel₀ ha0 hcoe
  have hakey : ∃ a' : NumberField.RingOfIntegers K, a' ≠ 0 ∧ ∃ ha' : a' ∈ Δmin,
      (∀ q : (NumberField.RingOfIntegers K ⧸ Δmin), a' • q = 0) ∧
      (∀ f : Δmin →ₗ[NumberField.RingOfIntegers K] Δmin, ∃ r : NumberField.RingOfIntegers K, f ⟨a', ha'⟩ = r • ⟨a', ha'⟩ ∧
        ∀ x : Δmin, (x : NumberField.RingOfIntegers K) * (f ⟨a', ha'⟩ : NumberField.RingOfIntegers K) = a' * (f x : NumberField.RingOfIntegers K)) ∧
      (∀ f : Δmin →ₗ[NumberField.RingOfIntegers K] (NumberField.RingOfIntegers K), ∃ r : NumberField.RingOfIntegers K, ∀ x : Δmin, a' * f x = r * (x : NumberField.RingOfIntegers K)) ∧
      (∀ f : Δmin →ₗ[NumberField.RingOfIntegers K] (NumberField.RingOfIntegers K ⧸ Δmin), ∀ x : Δmin, a' • f x = 0) ∧
      (∀ x : Δmin, x ≠ 0 → a' • x ≠ 0) := by
    refine ⟨a, ha0, haI, fun q => hsmulQ a haI q, ?_, ?_, ?_, ?_⟩
    · intro f
      obtain ⟨r, hr, -⟩ := hclass f
      refine ⟨r, hr a0, fun x => ?_⟩
      have h := hkeyΔ f x
      have hcoe := congrArg Subtype.val h
      simp only [Submodule.coe_smul, smul_eq_mul] at hcoe
      exact hcoe.symm
    · intro f
      refine ⟨f a0, fun x => ?_⟩
      have h := hkeyRing f x
      simp only [smul_eq_mul] at h
      rw [h, mul_comm]
    · intro f x
      rw [hkeyQ f x]
      exact hsmulQ (x : NumberField.RingOfIntegers K) x.2 (f a0)
    · intro x hx hax
      apply hx
      have hcoe := congrArg Subtype.val hax
      simp only [Submodule.coe_smul, smul_eq_mul, Submodule.coe_zero] at hcoe
      apply Subtype.ext
      show (x : NumberField.RingOfIntegers K) = ((0 : Δmin) : NumberField.RingOfIntegers K)
      exact (mul_eq_zero.mp hcoe).resolve_left ha0
  exact ⟨hbot, hfin, hclass, hmultiff, hhomQ, hevalΔ, hevalQ, hcomm, hinj,
    hsurj, hbij, hscalar, hakey⟩
