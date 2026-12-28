import Mathlib

theorem Conjectures.Bsd.DeltaMinSmithLatticeApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ Finite (NumberField.RingOfIntegers K ⧸ Δmin) ∧ Nat.card (NumberField.RingOfIntegers K ⧸ Δmin) = Δmin.absNorm ∧ ∃ d : ℕ, ∃ b : Module.Basis (Fin d) ℤ (NumberField.RingOfIntegers K), ∃ a : Fin d → ℤ, 0 < d ∧ d = Module.finrank ℤ (NumberField.RingOfIntegers K) ∧ (∀ i : Fin d, a i ≠ 0) ∧ (∀ x : NumberField.RingOfIntegers K, x ∈ Δmin ↔ ∃ c : Fin d → ℤ, x = ∑ i : Fin d, c i • (a i • b i)) ∧ (∏ i : Fin d, (a i).natAbs) = Δmin.absNorm ∧ ((∀ i : Fin d, (a i).natAbs = 1) ↔ Δmin = ⊤) ∧ (∀ i : Fin d, a i • b i ∈ Δmin)) := by
  classical
  intro K _ _ _ E _ _ Δmin
  have key0 : ∀ (f : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) → Ideal (NumberField.RingOfIntegers K)), (∀ v, f v ≠ 0) → finprod f ≠ 0 := by
    intro f hf
    by_cases h : (Function.mulSupport f).Finite
    · rw [finprod_eq_prod_of_mulSupport_subset f (s := h.toFinset) (by simp)]
      exact Finset.prod_ne_zero_iff.mpr (fun v _ => hf v)
    · rw [finprod_of_infinite_mulSupport h]
      exact one_ne_zero
  have hne : Δmin ≠ 0 := key0 _ (fun v => pow_ne_zero _ (by simpa using v.ne_bot))
  have hbot : Δmin ≠ ⊥ := by simpa using hne
  haveI : Finite (NumberField.RingOfIntegers K ⧸ Δmin) := Ideal.finiteQuotientOfFreeOfNeBot _ hbot
  haveI : Fintype (NumberField.RingOfIntegers K ⧸ Δmin) := Fintype.ofFinite _
  have hcard : Nat.card (NumberField.RingOfIntegers K ⧸ Δmin) = Δmin.absNorm := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  set N : Submodule ℤ (NumberField.RingOfIntegers K) := Δmin.restrictScalars ℤ with hN
  obtain ⟨n, s⟩ := Submodule.smithNormalForm (Module.finBasis ℤ (NumberField.RingOfIntegers K)) N
  have hfinN : Module.finrank ℤ ↥N = n := by
    rw [Module.finrank_eq_card_basis s.bN]
    simp
  have hle1 : n ≤ Module.finrank ℤ (NumberField.RingOfIntegers K) := by
    rw [← hfinN]
    exact LinearMap.finrank_le_finrank_of_injective
      (Submodule.injective_subtype N)
  obtain ⟨c, hcΔ, hc0⟩ : ∃ c ∈ Δmin, c ≠ 0 := by
    by_contra h
    push_neg at h
    apply hne
    have hbot2 : Δmin = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      simpa using h x hx
    simpa using hbot2
  let g : (NumberField.RingOfIntegers K) →ₗ[ℤ] ↥N :=
    (LinearMap.mul ℤ (NumberField.RingOfIntegers K) c).codRestrict N
      (fun x => Ideal.mul_mem_right x Δmin hcΔ)
  have hginj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot]
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have h1 : c * x = 0 := congrArg Subtype.val hx
    exact (mul_eq_zero.mp h1).resolve_left hc0
  have hle2 : Module.finrank ℤ (NumberField.RingOfIntegers K) ≤ n := by
    rw [← hfinN]
    exact LinearMap.finrank_le_finrank_of_injective hginj
  have hn : n = Module.finrank ℤ (NumberField.RingOfIntegers K) := le_antisymm hle1 hle2
  have hpos : 0 < n := by
    rw [hn]
    exact Module.finrank_pos
  have hbij : Function.Bijective s.f := by
    apply (Fintype.bijective_iff_injective_and_card s.f).mpr
    refine ⟨s.f.injective, ?_⟩
    simp [hn]
  set e : Fin n ≃ Fin (Module.finrank ℤ (NumberField.RingOfIntegers K)) := Equiv.ofBijective s.f hbij with he
  set b : Module.Basis (Fin n) ℤ (NumberField.RingOfIntegers K) := s.bM.reindex e.symm with hb
  have hbi : ∀ i : Fin n, b i = s.bM (s.f i) := by
    intro i
    simp [hb, he]
  have ha0 : ∀ i : Fin n, s.a i ≠ 0 := by
    intro i hi
    have h1 : (s.bN i : NumberField.RingOfIntegers K) = 0 := by
      rw [s.snf i, hi]
      simp
    have h2 : s.bN i = 0 := Subtype.ext h1
    exact (Module.Basis.ne_zero s.bN i) h2
  have hmem : ∀ i : Fin n, s.a i • b i ∈ Δmin := by
    intro i
    have h1 : s.a i • b i = (s.bN i : NumberField.RingOfIntegers K) := by
      rw [hbi i, ← s.snf i]
    rw [h1]
    exact (s.bN i).2
  have hspan : ∀ x : NumberField.RingOfIntegers K, x ∈ Δmin ↔
      ∃ c : Fin n → ℤ, x = ∑ i : Fin n, c i • (s.a i • b i) := by
    intro x
    constructor
    · intro hx
      refine ⟨fun i => s.bN.repr ⟨x, hx⟩ i, ?_⟩
      have h1 : (⟨x, hx⟩ : ↥N) = ∑ i : Fin n, s.bN.repr ⟨x, hx⟩ i • s.bN i :=
        (s.bN.sum_repr ⟨x, hx⟩).symm
      have h2 := congrArg Subtype.val h1
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
      calc x = ∑ i : Fin n, s.bN.repr ⟨x, hx⟩ i • (s.bN i : NumberField.RingOfIntegers K) := h2
        _ = ∑ i : Fin n, s.bN.repr ⟨x, hx⟩ i • (s.a i • b i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [s.snf i, hbi i]
    · rintro ⟨c, rfl⟩
      apply sum_mem
      intro i _
      exact zsmul_mem (hmem i) (c i)
  have hNspan : N = Submodule.span ℤ (Set.range fun i => s.a i • b i) := by
    ext x
    simp only [Submodule.mem_span_range_iff_exists_fun]
    constructor
    · intro hx
      obtain ⟨c, hc⟩ := (hspan x).mp hx
      exact ⟨c, hc.symm⟩
    · rintro ⟨c, hc⟩
      rw [← hc]
      exact (hspan _).mpr ⟨c, rfl⟩
  have hcardspan : ∀ (d : ℕ) (bb : Module.Basis (Fin d) ℤ (NumberField.RingOfIntegers K))
      (aa : Fin d → ℤ), (∀ i, aa i ≠ 0) →
      Nat.card ((NumberField.RingOfIntegers K) ⧸ Submodule.span ℤ (Set.range fun i => aa i • bb i)) =
        ∏ i, (aa i).natAbs := by
    intro d bb aa haa
    let φ : (NumberField.RingOfIntegers K) →ₗ[ℤ] ∀ i, ZMod (aa i).natAbs :=
      LinearMap.pi fun i =>
        (Int.castAddHom (ZMod (aa i).natAbs)).toIntLinearMap ∘ₗ bb.coord i
    have hφ : ∀ (x : NumberField.RingOfIntegers K) (i : Fin d),
        φ x i = ((bb.repr x i : ℤ) : ZMod (aa i).natAbs) := by
      intro x i
      simp [φ, Module.Basis.coord_apply]
    have hsurj : Function.Surjective φ := by
      intro y
      have hchoice : ∀ i : Fin d, ∃ r : ℤ, ((r : ℤ) : ZMod (aa i).natAbs) = y i := by
        intro i
        haveI : NeZero (aa i).natAbs := ⟨Int.natAbs_ne_zero.mpr (haa i)⟩
        exact ZMod.intCast_surjective (y i)
      choose r hr using hchoice
      refine ⟨∑ i, r i • bb i, ?_⟩
      funext j
      rw [hφ]
      have hrepr : bb.repr (∑ i, r i • bb i) j = r j := by
          simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
            Finsupp.smul_apply,
            Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [hrepr, hr j]
    have hker : LinearMap.ker φ =
        Submodule.span ℤ (Set.range fun i => aa i • bb i) := by
      ext x
      simp only [LinearMap.mem_ker, Submodule.mem_span_range_iff_exists_fun]
      constructor
      · intro hx
        have hdvd : ∀ i, aa i ∣ bb.repr x i := by
          intro i
          have h0 : φ x i = 0 := by rw [hx]; rfl
          rw [hφ] at h0
          have h1 : ((aa i).natAbs : ℤ) ∣ bb.repr x i :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
          exact dvd_trans (Int.dvd_natAbs.mpr dvd_rfl) h1
        choose c hc using hdvd
        refine ⟨c, ?_⟩
        calc (∑ i, c i • (aa i • bb i)) = ∑ i, bb.repr x i • bb i := by
              apply Finset.sum_congr rfl
              intro i _
              rw [smul_smul, mul_comm (c i) (aa i), ← hc i]
          _ = x := bb.sum_repr x
      · rintro ⟨c, rfl⟩
        funext j
        rw [hφ]
        have hrepr : bb.repr (∑ i, c i • (aa i • bb i)) j = c j * aa j := by
          have h1 : (∑ i, c i • (aa i • bb i)) = ∑ i, (c i * aa i) • bb i := by
            apply Finset.sum_congr rfl
            intro i _
            rw [smul_smul]
          rw [h1]
          simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
            Finsupp.smul_apply,
            Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [hrepr]
        have hzero : ((aa j : ℤ) : ZMod (aa j).natAbs) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
          exact Int.natAbs_dvd.mpr dvd_rfl
        push_cast
        rw [hzero, mul_zero]
        rfl
    calc Nat.card ((NumberField.RingOfIntegers K) ⧸ Submodule.span ℤ (Set.range fun i => aa i • bb i))
        = Nat.card ((NumberField.RingOfIntegers K) ⧸ LinearMap.ker φ) := by rw [hker]
      _ = Nat.card (∀ i, ZMod (aa i).natAbs) :=
          Nat.card_congr (LinearMap.quotKerEquivOfSurjective φ hsurj).toEquiv
      _ = ∏ i, (aa i).natAbs := by
          haveI : ∀ i, NeZero (aa i).natAbs :=
            fun i => ⟨Int.natAbs_ne_zero.mpr (haa i)⟩
          haveI : ∀ i, Fintype (ZMod (aa i).natAbs) := fun i => inferInstance
          rw [Nat.card_eq_fintype_card, Fintype.card_pi]
          apply Finset.prod_congr rfl
          intro i _
          exact ZMod.card _
  have hprod : (∏ i : Fin n, (s.a i).natAbs) = Δmin.absNorm := by
    rw [← hcard]
    have h1 : Nat.card ((NumberField.RingOfIntegers K) ⧸ N) = ∏ i : Fin n, (s.a i).natAbs := by
      have hcong : Nat.card ((NumberField.RingOfIntegers K) ⧸ N) =
          Nat.card ((NumberField.RingOfIntegers K) ⧸ Submodule.span ℤ (Set.range fun i => s.a i • b i)) :=
        congrArg (fun p : Submodule ℤ (NumberField.RingOfIntegers K) => Nat.card ((NumberField.RingOfIntegers K) ⧸ p)) hNspan
      rw [hcong]
      exact hcardspan n b s.a ha0
    have h2 : Nat.card ((NumberField.RingOfIntegers K) ⧸ Δmin) = Nat.card ((NumberField.RingOfIntegers K) ⧸ N) := rfl
    rw [h2, h1]
  have htop : (∀ i : Fin n, (s.a i).natAbs = 1) ↔ Δmin = ⊤ := by
    constructor
    · intro h
      have h1 : Δmin.absNorm = 1 := by
        rw [← hprod]
        simp [h]
      have h2 : Nat.card ((NumberField.RingOfIntegers K) ⧸ Δmin) = 1 := by rw [hcard, h1]
      have h3 : Subsingleton ((NumberField.RingOfIntegers K) ⧸ Δmin) :=
        Nat.card_eq_one_iff_unique.mp h2 |>.1
      rw [Ideal.eq_top_iff_one]
      have h4 : (Ideal.Quotient.mk Δmin (1 : NumberField.RingOfIntegers K)) = 0 := Subsingleton.elim _ _
      exact (Ideal.Quotient.eq_zero_iff_mem).mp h4
    · intro h
      have h1 : Δmin.absNorm = 1 := by
        rw [h]
        simp
      rw [← hprod] at h1
      intro i
      exact Nat.eq_one_of_dvd_one (by
        rw [← h1]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  exact ⟨hbot, inferInstance, hcard, n, b, s.a, hpos, hn, ha0, hspan, hprod,
    htop, hmem⟩
