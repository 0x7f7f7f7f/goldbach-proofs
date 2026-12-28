import Mathlib

theorem Conjectures.Bsd.DeltaMinProjectiveSplittingApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ Finite (NumberField.RingOfIntegers K ⧸ Δmin) ∧ Module.Projective (NumberField.RingOfIntegers K) Δmin ∧ Module.Finite (NumberField.RingOfIntegers K) Δmin ∧ IsNoetherian (NumberField.RingOfIntegers K) Δmin ∧ (∃ n : ℕ, ∃ x : Fin n → Δmin, ∃ φ : Fin n → (Δmin →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K), (∀ y : Δmin, y = ∑ i : Fin n, φ i y • x i) ∧ Submodule.span (NumberField.RingOfIntegers K) (Set.range x) = ⊤) ∧ (∃ n : ℕ, ∃ s : Δmin →ₗ[NumberField.RingOfIntegers K] (Fin n → NumberField.RingOfIntegers K), ∃ p : (Fin n → NumberField.RingOfIntegers K) →ₗ[NumberField.RingOfIntegers K] Δmin, p ∘ₗ s = LinearMap.id ∧ Function.Injective s ∧ Function.Surjective p) ∧ (∀ (M : Type) [AddCommGroup M] [Module (NumberField.RingOfIntegers K) M] (f : M →ₗ[NumberField.RingOfIntegers K] Δmin), Function.Surjective f → ∃ g : Δmin →ₗ[NumberField.RingOfIntegers K] M, f ∘ₗ g = LinearMap.id) ∧ (∀ (M N : Type) [AddCommGroup M] [Module (NumberField.RingOfIntegers K) M] [AddCommGroup N] [Module (NumberField.RingOfIntegers K) N] (f : M →ₗ[NumberField.RingOfIntegers K] N) (g : Δmin →ₗ[NumberField.RingOfIntegers K] N), Function.Surjective f → ∃ h : Δmin →ₗ[NumberField.RingOfIntegers K] M, f ∘ₗ h = g) ∧ (∀ n : ℕ, Δmin ^ n ≠ ⊥ ∧ Finite (NumberField.RingOfIntegers K ⧸ Δmin ^ n) ∧ Module.Projective (NumberField.RingOfIntegers K) ↥(Δmin ^ n)) ∧ (∀ J : Ideal (NumberField.RingOfIntegers K), J ≠ ⊥ → Δmin * J ≠ ⊥ ∧ Finite (NumberField.RingOfIntegers K ⧸ Δmin * J) ∧ Module.Projective (NumberField.RingOfIntegers K) ↥(Δmin * J)) ∧ ((∃ g : (NumberField.RingOfIntegers K) →ₗ[NumberField.RingOfIntegers K] Δmin, Δmin.subtype ∘ₗ g = LinearMap.id) ↔ Δmin = ⊤) ∧ (∃ a : NumberField.RingOfIntegers K, a ≠ 0 ∧ a ∈ Δmin ∧ (∀ q : (NumberField.RingOfIntegers K ⧸ Δmin), a • q = 0) ∧ (∀ y : Δmin, a • y = 0 → y = 0))) := by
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
  have hsumFin : ∀ (l : List (K × K)) (g : K × K → K),
      ∑ i : Fin l.length, g (l.get i) = (l.map g).sum := by
    intro l g
    calc ∑ i : Fin l.length, g (l.get i) =
          (List.ofFn fun i : Fin l.length => g (l.get i)).sum :=
        List.sum_ofFn.symm
      _ = ((List.ofFn l.get).map g).sum := by
          rw [List.map_ofFn]
          rfl
      _ = (l.map g).sum := by rw [List.ofFn_get]
  have hcoord : ∀ I : Ideal (NumberField.RingOfIntegers K), I ≠ ⊥ → ∃ n : ℕ, ∃ x : Fin n → I,
      ∃ φ : Fin n → (I →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K), ∀ y : I, y = ∑ i : Fin n, φ i y • x i := by
    intro I hI
    have hF : (I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)⁻¹ *
        (I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) = 1 :=
      inv_mul_cancel₀ (by simp [hI])
    have h1mem : (1 : K) ∈ (I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)⁻¹ *
        (I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) := by
      rw [hF]
      exact FractionalIdeal.one_mem_one _
    obtain ⟨l, hl, hlsum⟩ : ∃ l : List (K × K),
        (∀ p ∈ l, p.1 ∈ (I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)⁻¹ ∧
          p.2 ∈ (I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)) ∧
        (l.map fun p => p.1 * p.2).sum = 1 := by
      refine FractionalIdeal.mul_induction_on h1mem
        (C := fun z => ∃ l : List (K × K),
          (∀ p ∈ l, p.1 ∈ (I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)⁻¹ ∧
            p.2 ∈ (I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)) ∧
          (l.map fun p => p.1 * p.2).sum = z) ?_ ?_
      · intro u hu v hv
        exact ⟨[(u, v)], by intro p hp; simp only [List.mem_singleton] at hp; rw [hp]; exact ⟨hu, hv⟩, by simp⟩
      · intro u v hu hv
        obtain ⟨l, hl, hsum⟩ := hu
        obtain ⟨m, hm, hsum2⟩ := hv
        refine ⟨l ++ m, ?_, ?_⟩
        · intro p hp
          rw [List.mem_append] at hp
          cases hp with
          | inl hp => exact hl p hp
          | inr hp => exact hm p hp
        · simp [hsum, hsum2]
    have hmem : ∀ i : Fin l.length, ∃ y : I,
        algebraMap (NumberField.RingOfIntegers K) K (y : NumberField.RingOfIntegers K) = (l.get i).2 := by
      intro i
      have hi := (hl (l.get i) (List.get_mem l i)).2
      obtain ⟨y, hyI, hy⟩ := (FractionalIdeal.mem_coeIdeal _).mp hi
      exact ⟨⟨y, hyI⟩, hy⟩
    choose x hx using hmem
    have hmult : ∀ (i : Fin l.length) (y : I), ∃ z : NumberField.RingOfIntegers K,
        (l.get i).1 * algebraMap (NumberField.RingOfIntegers K) K (y : NumberField.RingOfIntegers K) = algebraMap (NumberField.RingOfIntegers K) K z := by
      intro i y
      have hi := (hl (l.get i) (List.get_mem l i)).1
      have hz := (FractionalIdeal.mem_inv_iff (by simp [hI] :
        (I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K) ≠ 0)).mp hi
        (algebraMap (NumberField.RingOfIntegers K) K (y : NumberField.RingOfIntegers K))
        ((FractionalIdeal.mem_coeIdeal _).mpr ⟨(y : NumberField.RingOfIntegers K), y.2, rfl⟩)
      obtain ⟨w, hw⟩ := (FractionalIdeal.mem_one_iff _).mp hz
      exact ⟨w, hw.symm⟩
    set φ : Fin l.length → (I →ₗ[NumberField.RingOfIntegers K] NumberField.RingOfIntegers K) := fun i =>
      { toFun := fun y => Classical.choose (hmult i y),
         map_add' := by
           intro y z
           apply IsFractionRing.injective (NumberField.RingOfIntegers K) K
           rw [map_add, ← Classical.choose_spec (hmult i y),
             ← Classical.choose_spec (hmult i z),
             ← Classical.choose_spec (hmult i (y + z))]
           simp [mul_add],
         map_smul' := by
           intro r y
           apply IsFractionRing.injective (NumberField.RingOfIntegers K) K
           show algebraMap (NumberField.RingOfIntegers K) K (Classical.choose (hmult i (r • y))) =
             algebraMap (NumberField.RingOfIntegers K) K (r * Classical.choose (hmult i y))
           rw [map_mul, ← Classical.choose_spec (hmult i (r • y)),
             ← Classical.choose_spec (hmult i y)]
           simp only [Submodule.coe_smul, smul_eq_mul, map_mul]
           ring } with hφdef
    have hφ : ∀ (i : Fin l.length) (y : I),
        (l.get i).1 * algebraMap (NumberField.RingOfIntegers K) K (y : NumberField.RingOfIntegers K) =
          algebraMap (NumberField.RingOfIntegers K) K (φ i y) :=
      fun i y => Classical.choose_spec (hmult i y)
    refine ⟨l.length, x, φ, fun y => ?_⟩
    apply Subtype.ext
    apply IsFractionRing.injective (NumberField.RingOfIntegers K) K
    have hsum : algebraMap (NumberField.RingOfIntegers K) K
        ((∑ i : Fin l.length, φ i y • x i : I) : NumberField.RingOfIntegers K) =
        algebraMap (NumberField.RingOfIntegers K) K (y : NumberField.RingOfIntegers K) := by
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul, smul_eq_mul, map_sum, map_mul, ← hφ, hx]
      have hfactor : (∑ i : Fin l.length,
            (l.get i).1 * algebraMap (NumberField.RingOfIntegers K) K (y : NumberField.RingOfIntegers K) * (l.get i).2) =
          algebraMap (NumberField.RingOfIntegers K) K (y : NumberField.RingOfIntegers K) *
            ∑ i : Fin l.length, (l.get i).1 * (l.get i).2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hfactor, hsumFin l (fun p => p.1 * p.2), hlsum, mul_one]
    rw [hsum]
  have hproj : ∀ I : Ideal (NumberField.RingOfIntegers K), I ≠ ⊥ → Module.Projective (NumberField.RingOfIntegers K) I := by
    intro I hI
    obtain ⟨n, x, φ, hrecon⟩ := hcoord I hI
    set s : I →ₗ[NumberField.RingOfIntegers K] (Fin n → NumberField.RingOfIntegers K) := LinearMap.pi φ with hsdef
    set p : (Fin n → NumberField.RingOfIntegers K) →ₗ[NumberField.RingOfIntegers K] I :=
      { toFun := fun v => ∑ i : Fin n, v i • x i,
         map_add' := by
           intro u v
           rw [← Finset.sum_add_distrib]
           apply Finset.sum_congr rfl
           intro i _
           show (u i + v i) • x i = u i • x i + v i • x i
           module,
         map_smul' := by
           intro r v
           simp [Finset.smul_sum, smul_smul, mul_comm r] } with hpdef
    have hps : p ∘ₗ s = LinearMap.id := by
      apply LinearMap.ext
      intro y
      show (∑ i : Fin n, φ i y • x i) = y
      exact (hrecon y).symm
    exact Module.Projective.of_split s p hps
  obtain ⟨n, x, φ, hrecon⟩ := hcoord Δmin hbot
  have hspan : Submodule.span (NumberField.RingOfIntegers K) (Set.range x) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    rw [hrecon y]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hsplitfree : ∃ n : ℕ, ∃ s : Δmin →ₗ[NumberField.RingOfIntegers K] (Fin n → NumberField.RingOfIntegers K),
      ∃ p : (Fin n → NumberField.RingOfIntegers K) →ₗ[NumberField.RingOfIntegers K] Δmin, p ∘ₗ s = LinearMap.id ∧
      Function.Injective s ∧ Function.Surjective p := by
    set s : Δmin →ₗ[NumberField.RingOfIntegers K] (Fin n → NumberField.RingOfIntegers K) := LinearMap.pi φ with hsdef
    set p : (Fin n → NumberField.RingOfIntegers K) →ₗ[NumberField.RingOfIntegers K] Δmin :=
      { toFun := fun v => ∑ i : Fin n, v i • x i,
         map_add' := by
           intro u v
           rw [← Finset.sum_add_distrib]
           apply Finset.sum_congr rfl
           intro i _
           show (u i + v i) • x i = u i • x i + v i • x i
           module,
         map_smul' := by
           intro r v
           simp [Finset.smul_sum, smul_smul, mul_comm r] } with hpdef
    have hps : p ∘ₗ s = LinearMap.id := by
      apply LinearMap.ext
      intro y
      show (∑ i : Fin n, φ i y • x i) = y
      exact (hrecon y).symm
    refine ⟨n, s, p, hps, ?_, ?_⟩
    · intro y z hyz
      have hpy : p (s y) = y := by
        have h := congrFun (congrArg DFunLike.coe hps) y
        simpa using h
      have hpz : p (s z) = z := by
        have h := congrFun (congrArg DFunLike.coe hps) z
        simpa using h
      rw [← hpy, ← hpz, hyz]
    · intro y
      refine ⟨s y, ?_⟩
      have h := congrFun (congrArg DFunLike.coe hps) y
      simpa using h
  have hsplit : ∀ (M : Type) [AddCommGroup M] [Module (NumberField.RingOfIntegers K) M]
      (f : M →ₗ[NumberField.RingOfIntegers K] Δmin), Function.Surjective f →
      ∃ g : Δmin →ₗ[NumberField.RingOfIntegers K] M, f ∘ₗ g = LinearMap.id := by
    intro M _ _ f hf
    have hchoice : ∀ i : Fin n, ∃ m : M, f m = x i := fun i => hf (x i)
    choose m hm using hchoice
    set g : Δmin →ₗ[NumberField.RingOfIntegers K] M :=
      { toFun := fun y => ∑ i : Fin n, φ i y • m i,
         map_add' := by
           intro y z
           rw [← Finset.sum_add_distrib]
           apply Finset.sum_congr rfl
           intro i _
           simp only [map_add]
           module,
         map_smul' := by
           intro r y
           simp [Finset.smul_sum, smul_smul, mul_comm r] } with hgdef
    refine ⟨g, ?_⟩
    apply LinearMap.ext
    intro y
    show f (∑ i : Fin n, φ i y • m i) = y
    rw [map_sum]
    simp only [map_smul, hm]
    exact (hrecon y).symm
  have hlift : ∀ (M N : Type) [AddCommGroup M] [Module (NumberField.RingOfIntegers K) M]
      [AddCommGroup N] [Module (NumberField.RingOfIntegers K) N] (f : M →ₗ[NumberField.RingOfIntegers K] N)
      (g : Δmin →ₗ[NumberField.RingOfIntegers K] N), Function.Surjective f →
      ∃ h : Δmin →ₗ[NumberField.RingOfIntegers K] M, f ∘ₗ h = g := by
    intro M N _ _ _ _ f g hf
    have hchoice : ∀ i : Fin n, ∃ m : M, f m = g (x i) := fun i => hf (g (x i))
    choose m hm using hchoice
    set h : Δmin →ₗ[NumberField.RingOfIntegers K] M :=
      { toFun := fun y => ∑ i : Fin n, φ i y • m i,
         map_add' := by
           intro y z
           rw [← Finset.sum_add_distrib]
           apply Finset.sum_congr rfl
           intro i _
           simp only [map_add]
           module,
         map_smul' := by
           intro r y
           simp [Finset.smul_sum, smul_smul, mul_comm r] } with hhdef
    refine ⟨h, ?_⟩
    apply LinearMap.ext
    intro y
    show f (∑ i : Fin n, φ i y • m i) = g y
    rw [map_sum]
    simp only [map_smul, hm]
    have hfactor : (∑ i : Fin n, φ i y • g (x i)) =
        g (∑ i : Fin n, φ i y • x i) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul]
    rw [hfactor, ← hrecon y]
  have hpowers : ∀ m : ℕ, Δmin ^ m ≠ ⊥ ∧ Finite (NumberField.RingOfIntegers K ⧸ Δmin ^ m) ∧
      Module.Projective (NumberField.RingOfIntegers K) ↥(Δmin ^ m) := by
    intro m
    have hne2 : Δmin ^ m ≠ 0 := pow_ne_zero m hne
    have hbot2 : Δmin ^ m ≠ ⊥ := by simpa using hne2
    exact ⟨hbot2, Ideal.finiteQuotientOfFreeOfNeBot _ hbot2, hproj _ hbot2⟩
  have hprod : ∀ J : Ideal (NumberField.RingOfIntegers K), J ≠ ⊥ → Δmin * J ≠ ⊥ ∧
      Finite (NumberField.RingOfIntegers K ⧸ Δmin * J) ∧ Module.Projective (NumberField.RingOfIntegers K) ↥(Δmin * J) := by
    intro J hJ
    have hne2 : Δmin * J ≠ 0 := mul_ne_zero hne (by simpa using hJ)
    have hbot2 : Δmin * J ≠ ⊥ := by simpa using hne2
    exact ⟨hbot2, Ideal.finiteQuotientOfFreeOfNeBot _ hbot2, hproj _ hbot2⟩
  have hincl : (∃ g : (NumberField.RingOfIntegers K) →ₗ[NumberField.RingOfIntegers K] Δmin,
      Δmin.subtype ∘ₗ g = LinearMap.id) ↔ Δmin = ⊤ := by
    constructor
    · rintro ⟨g, hg⟩
      rw [Ideal.eq_top_iff_one]
      have h := congrFun (congrArg DFunLike.coe hg) 1
      simp only [LinearMap.comp_apply, LinearMap.id_apply,
        Submodule.coe_subtype] at h
      rw [← h]
      exact (g 1).2
    · intro htop
      set g : (NumberField.RingOfIntegers K) →ₗ[NumberField.RingOfIntegers K] Δmin :=
        { toFun := fun r => ⟨r, by rw [htop]; exact Submodule.mem_top⟩,
           map_add' := by
             intro u v
             ext
             simp,
           map_smul' := by
             intro r u
             ext
             simp } with hgdef
      refine ⟨g, ?_⟩
      apply LinearMap.ext
      intro r
      rfl
  have hakey : ∃ a' : NumberField.RingOfIntegers K, a' ≠ 0 ∧ a' ∈ Δmin ∧
      (∀ q : (NumberField.RingOfIntegers K ⧸ Δmin), a' • q = 0) ∧ (∀ y : Δmin, a' • y = 0 → y = 0) := by
    refine ⟨a, ha0, haI, ?_, ?_⟩
    · intro q
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Δmin.mul_mem_right b haI)
    · intro y hy
      have hcoe := congrArg Subtype.val hy
      simp only [Submodule.coe_smul, smul_eq_mul, Submodule.coe_zero] at hcoe
      apply Subtype.ext
      show (y : NumberField.RingOfIntegers K) = ((0 : Δmin) : NumberField.RingOfIntegers K)
      exact (mul_eq_zero.mp hcoe).resolve_left ha0
  exact ⟨hbot, hfin, hproj Δmin hbot, inferInstance, inferInstance,
    ⟨n, x, φ, hrecon, hspan⟩, hsplitfree, hsplit, hlift, hpowers, hprod,
    hincl, hakey⟩
