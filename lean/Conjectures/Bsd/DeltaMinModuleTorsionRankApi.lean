import Mathlib

theorem Conjectures.Bsd.DeltaMinModuleTorsionRankApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ Finite (NumberField.RingOfIntegers K ⧸ Δmin) ∧ Module.Finite (NumberField.RingOfIntegers K) Δmin ∧ Module.Finite (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) ∧ IsNoetherian (NumberField.RingOfIntegers K) Δmin ∧ IsNoetherian (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) ∧ NoZeroSMulDivisors (NumberField.RingOfIntegers K) Δmin ∧ Module.Flat (NumberField.RingOfIntegers K) Δmin ∧ Module.IsTorsion (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) ∧ ¬ Module.IsTorsion (NumberField.RingOfIntegers K) Δmin ∧ (∀ x : (NumberField.RingOfIntegers K ⧸ Δmin), ∃ a : NumberField.RingOfIntegers K, a ≠ 0 ∧ a • x = 0) ∧ (∃ x : Δmin, x ≠ 0 ∧ ∀ a : NumberField.RingOfIntegers K, a • x = 0 → a = 0) ∧ Module.rank (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) = 0 ∧ Module.rank (NumberField.RingOfIntegers K) Δmin = 1 ∧ Module.annihilator (NumberField.RingOfIntegers K) Δmin = ⊥ ∧ (∀ f : (NumberField.RingOfIntegers K ⧸ Δmin) →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K, f = 0) ∧ (∀ f : (NumberField.RingOfIntegers K ⧸ Δmin) →ₗ[NumberField.RingOfIntegers K] Δmin, f = 0) ∧ Function.Injective Δmin.subtype ∧ Function.Surjective (Submodule.mkQ Δmin) ∧ LinearMap.ker (Submodule.mkQ Δmin) = Δmin ∧ Function.Exact Δmin.subtype (Submodule.mkQ Δmin) ∧ (Subsingleton (NumberField.RingOfIntegers K ⧸ Δmin) ↔ Δmin = ⊤) ∧ (Module.Projective (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) ↔ Δmin = ⊤) ∧ (Module.Flat (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) ↔ Δmin = ⊤)) := by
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
  have hsmul : ∀ x : (NumberField.RingOfIntegers K ⧸ Δmin), a • x = 0 := by
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Δmin.mul_mem_right b haI)
  have hnz : NoZeroSMulDivisors (NumberField.RingOfIntegers K) Δmin := by
    constructor
    intro c x h
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      have hprod : c * (x : NumberField.RingOfIntegers K) = 0 := by
        simpa using congrArg Subtype.val h
      have hx : (x : NumberField.RingOfIntegers K) = 0 := (mul_eq_zero.mp hprod).resolve_left hc
      exact Subtype.ext hx
  have htors : ∀ x : (NumberField.RingOfIntegers K ⧸ Δmin), ∃ c : NumberField.RingOfIntegers K, c ≠ 0 ∧ c • x = 0 :=
    fun x => ⟨a, ha0, hsmul x⟩
  have histors : Module.IsTorsion (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) := by
    intro x
    exact ⟨⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr ha0⟩, hsmul x⟩
  have hnotors : ¬ Module.IsTorsion (NumberField.RingOfIntegers K) Δmin := by
    intro htor
    obtain ⟨⟨r, hr⟩, hrx⟩ := htor (x := ⟨a, haI⟩)
    have hr0 : r ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hr
    have hprod : r * a = 0 := by
      simpa using congrArg Subtype.val hrx
    exact hr0 ((mul_eq_zero.mp hprod).resolve_right ha0)
  have hex : ∃ x : Δmin, x ≠ 0 ∧ ∀ c : NumberField.RingOfIntegers K, c • x = 0 → c = 0 := by
    refine ⟨⟨a, haI⟩, ?_, ?_⟩
    · intro hxa
      exact ha0 (by simpa using congrArg Subtype.val hxa)
    · intro c hc
      have hprod : c * a = 0 := by
        simpa using congrArg Subtype.val hc
      exact (mul_eq_zero.mp hprod).resolve_right ha0
  have hrankq : Module.rank (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) = 0 := rank_eq_zero_iff.mpr htors
  have hranki : Module.rank (NumberField.RingOfIntegers K) Δmin = 1 := by
    apply le_antisymm
    · calc Module.rank (NumberField.RingOfIntegers K) Δmin ≤ Module.rank (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K) :=
          Submodule.rank_le Δmin
      _ = 1 := Module.rank_self _
    · rw [Cardinal.one_le_iff_ne_zero]
      intro hrank0
      obtain ⟨c, hc0, hcx⟩ := rank_eq_zero_iff.mp hrank0 ⟨a, haI⟩
      have hprod : c * a = 0 := by
        simpa using congrArg Subtype.val hcx
      exact hc0 ((mul_eq_zero.mp hprod).resolve_right ha0)
  have hann : Module.annihilator (NumberField.RingOfIntegers K) Δmin = ⊥ := by
    rw [eq_bot_iff]
    intro c hc
    rw [Module.mem_annihilator] at hc
    have hca := hc ⟨a, haI⟩
    have hprod : c * a = 0 := by
      simpa using congrArg Subtype.val hca
    have hc0 : c = 0 := (mul_eq_zero.mp hprod).resolve_right ha0
    rw [hc0]
    exact Submodule.zero_mem _
  have hhom : ∀ f : (NumberField.RingOfIntegers K ⧸ Δmin) →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K, f = 0 := by
    intro f
    apply LinearMap.ext
    intro x
    have h1 : a • f x = 0 := by
      rw [← map_smul, hsmul x, map_zero]
    have h2 : a * f x = 0 := by simpa using h1
    rw [LinearMap.zero_apply]
    exact (mul_eq_zero.mp h2).resolve_left ha0
  have hhom2 : ∀ f : (NumberField.RingOfIntegers K ⧸ Δmin) →ₗ[NumberField.RingOfIntegers K] Δmin, f = 0 := by
    intro f
    apply LinearMap.ext
    intro x
    have h1 : a • f x = 0 := by
      rw [← map_smul, hsmul x, map_zero]
    have h2 : a * (f x : NumberField.RingOfIntegers K) = 0 := by
      simpa using congrArg Subtype.val h1
    have h4 : (f x : NumberField.RingOfIntegers K) = 0 := (mul_eq_zero.mp h2).resolve_left ha0
    rw [LinearMap.zero_apply]
    exact Subtype.ext h4
  have hinj : Function.Injective Δmin.subtype := fun x y h => Subtype.ext h
  have hsurj : Function.Surjective (Submodule.mkQ Δmin) :=
    Submodule.mkQ_surjective Δmin
  have hker : LinearMap.ker (Submodule.mkQ Δmin) = Δmin :=
    Submodule.ker_mkQ Δmin
  have hexact : Function.Exact Δmin.subtype (Submodule.mkQ Δmin) := by
    intro x
    constructor
    · intro hx
      exact ⟨⟨x, by rw [← hker]; exact hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      have hmem : Δmin.subtype y ∈ LinearMap.ker (Submodule.mkQ Δmin) := by
        rw [hker]
        exact y.2
      exact hmem
  have hsubsing : Subsingleton (NumberField.RingOfIntegers K ⧸ Δmin) ↔ Δmin = ⊤ := by
    constructor
    · intro hsub
      haveI := hsub
      rw [Ideal.eq_top_iff_one]
      have h1 : Ideal.Quotient.mk Δmin (1 : NumberField.RingOfIntegers K) = 0 := Subsingleton.elim _ _
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    · intro htop
      constructor
      intro x y
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hb : Ideal.Quotient.mk Δmin b = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [htop]; exact trivial)
      have hc : Ideal.Quotient.mk Δmin c = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [htop]; exact trivial)
      rw [hb, hc]
  have hflat : Module.Flat (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) ↔ Δmin = ⊤ := by
    constructor
    · intro hfl
      haveI := hfl
      have hreg := Module.IsTorsionFree.isSMulRegular (R := NumberField.RingOfIntegers K)
        (M := (NumberField.RingOfIntegers K ⧸ Δmin)) (r := a) (isRegular_iff_ne_zero.mpr ha0)
      have h2 : Ideal.Quotient.mk Δmin (1 : NumberField.RingOfIntegers K) = 0 := by
        apply hreg
        show a • Ideal.Quotient.mk Δmin (1 : NumberField.RingOfIntegers K) = a • 0
        rw [hsmul _, smul_zero]
      rw [Ideal.eq_top_iff_one]
      exact Ideal.Quotient.eq_zero_iff_mem.mp h2
    · intro htop
      haveI : Subsingleton (NumberField.RingOfIntegers K ⧸ Δmin) := hsubsing.mpr htop
      infer_instance
  have hproj : Module.Projective (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) ↔ Δmin = ⊤ := by
    constructor
    · intro hpr
      haveI := hpr
      exact hflat.mp inferInstance
    · intro htop
      haveI : Subsingleton (NumberField.RingOfIntegers K ⧸ Δmin) := hsubsing.mpr htop
      infer_instance
  exact ⟨hbot, hfin, inferInstance, inferInstance, inferInstance,
    inferInstance, hnz, inferInstance, histors,
    hnotors, htors, hex, hrankq, hranki, hann, hhom, hhom2, hinj, hsurj,
    hker, hexact, hsubsing, hproj, hflat⟩
