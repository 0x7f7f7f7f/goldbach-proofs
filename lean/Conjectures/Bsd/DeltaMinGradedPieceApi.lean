import Mathlib

theorem Conjectures.Bsd.DeltaMinGradedPieceApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ Finite (NumberField.RingOfIntegers K ⧸ Δmin) ∧ (∀ n : ℕ, Finite (↥(Δmin ^ n) ⧸ Submodule.comap (Δmin ^ n).subtype (Δmin ^ (n + 1))) ∧ Nat.card (↥(Δmin ^ n) ⧸ Submodule.comap (Δmin ^ n).subtype (Δmin ^ (n + 1))) = Δmin.absNorm ∧ Module.Finite (NumberField.RingOfIntegers K) (↥(Δmin ^ n) ⧸ Submodule.comap (Δmin ^ n).subtype (Δmin ^ (n + 1))) ∧ IsNoetherian (NumberField.RingOfIntegers K) (↥(Δmin ^ n) ⧸ Submodule.comap (Δmin ^ n).subtype (Δmin ^ (n + 1))) ∧ (∀ a : NumberField.RingOfIntegers K, (∀ q : (↥(Δmin ^ n) ⧸ Submodule.comap (Δmin ^ n).subtype (Δmin ^ (n + 1))), a • q = 0) ↔ a ∈ Δmin) ∧ ((∃ q : (↥(Δmin ^ n) ⧸ Submodule.comap (Δmin ^ n).subtype (Δmin ^ (n + 1))), q ≠ 0) ↔ Δmin ≠ ⊤) ∧ (Subsingleton (↥(Δmin ^ n) ⧸ Submodule.comap (Δmin ^ n).subtype (Δmin ^ (n + 1))) ↔ Δmin = ⊤) ∧ (∃ f : ↥(Δmin ^ n) →ₗ[NumberField.RingOfIntegers K] (↥(Δmin ^ n) ⧸ Submodule.comap (Δmin ^ n).subtype (Δmin ^ (n + 1))), Function.Surjective f ∧ ∀ x : ↥(Δmin ^ n), f x = 0 ↔ (x : NumberField.RingOfIntegers K) ∈ Δmin ^ (n + 1)) ∧ (∃ g : (NumberField.RingOfIntegers K ⧸ Δmin ^ (n + 1)) →+* (NumberField.RingOfIntegers K ⧸ Δmin ^ n), Function.Surjective g ∧ ∀ q : (NumberField.RingOfIntegers K ⧸ Δmin ^ (n + 1)), g q = 0 ↔ ∃ x ∈ Δmin ^ n, q = Ideal.Quotient.mk (Δmin ^ (n + 1)) x) ∧ Nat.card (NumberField.RingOfIntegers K ⧸ Δmin ^ (n + 1)) = Nat.card (NumberField.RingOfIntegers K ⧸ Δmin ^ n) * Nat.card (↥(Δmin ^ n) ⧸ Submodule.comap (Δmin ^ n).subtype (Δmin ^ (n + 1)))) ∧ (∀ m n : ℕ, ∃ f : (↥(Δmin ^ m) ⧸ Submodule.comap (Δmin ^ m).subtype (Δmin ^ (m + 1))) →ₗ[NumberField.RingOfIntegers K] (↥(Δmin ^ n) ⧸ Submodule.comap (Δmin ^ n).subtype (Δmin ^ (n + 1))) →ₗ[NumberField.RingOfIntegers K] (↥(Δmin ^ (m + n)) ⧸ Submodule.comap (Δmin ^ (m + n)).subtype (Δmin ^ ((m + n) + 1))), ∀ x : ↥(Δmin ^ m), ∀ y : ↥(Δmin ^ n), ∃ z : ↥(Δmin ^ (m + n)), (z : NumberField.RingOfIntegers K) = (x : NumberField.RingOfIntegers K) * (y : NumberField.RingOfIntegers K) ∧ f (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = Submodule.Quotient.mk z)) := by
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
  have hmain : ∀ I : Ideal (NumberField.RingOfIntegers K), I ≠ ⊥ →
      (∀ n : ℕ, Finite (↥(I ^ n) ⧸ Submodule.comap (I ^ n).subtype (I ^ (n + 1))) ∧
        Nat.card (↥(I ^ n) ⧸ Submodule.comap (I ^ n).subtype (I ^ (n + 1))) = I.absNorm ∧
        Module.Finite (NumberField.RingOfIntegers K) (↥(I ^ n) ⧸ Submodule.comap (I ^ n).subtype (I ^ (n + 1))) ∧
        IsNoetherian (NumberField.RingOfIntegers K) (↥(I ^ n) ⧸ Submodule.comap (I ^ n).subtype (I ^ (n + 1))) ∧
        (∀ a : NumberField.RingOfIntegers K, (∀ q : (↥(I ^ n) ⧸ Submodule.comap (I ^ n).subtype (I ^ (n + 1))),
          a • q = 0) ↔ a ∈ I) ∧
        ((∃ q : (↥(I ^ n) ⧸ Submodule.comap (I ^ n).subtype (I ^ (n + 1))), q ≠ 0) ↔ I ≠ ⊤) ∧
        (Subsingleton (↥(I ^ n) ⧸ Submodule.comap (I ^ n).subtype (I ^ (n + 1))) ↔ I = ⊤) ∧
        (∃ f : ↥(I ^ n) →ₗ[NumberField.RingOfIntegers K]
            (↥(I ^ n) ⧸ Submodule.comap (I ^ n).subtype (I ^ (n + 1))),
          Function.Surjective f ∧
          ∀ x : ↥(I ^ n), f x = 0 ↔ (x : NumberField.RingOfIntegers K) ∈ I ^ (n + 1)) ∧
        (∃ g : (NumberField.RingOfIntegers K ⧸ I ^ (n + 1)) →+* (NumberField.RingOfIntegers K ⧸ I ^ n), Function.Surjective g ∧
          ∀ q : (NumberField.RingOfIntegers K ⧸ I ^ (n + 1)), g q = 0 ↔
            ∃ x ∈ I ^ n, q = Ideal.Quotient.mk (I ^ (n + 1)) x) ∧
        Nat.card (NumberField.RingOfIntegers K ⧸ I ^ (n + 1)) = Nat.card (NumberField.RingOfIntegers K ⧸ I ^ n) *
          Nat.card (↥(I ^ n) ⧸ Submodule.comap (I ^ n).subtype (I ^ (n + 1)))) ∧
      (∀ m n : ℕ, ∃ f : (↥(I ^ m) ⧸ Submodule.comap (I ^ m).subtype (I ^ (m + 1))) →ₗ[NumberField.RingOfIntegers K]
          (↥(I ^ n) ⧸ Submodule.comap (I ^ n).subtype (I ^ (n + 1))) →ₗ[NumberField.RingOfIntegers K]
          (↥(I ^ (m + n)) ⧸ Submodule.comap (I ^ (m + n)).subtype (I ^ (m + n + 1))),
        ∀ x : ↥(I ^ m), ∀ y : ↥(I ^ n), ∃ z : ↥(I ^ (m + n)),
          (z : NumberField.RingOfIntegers K) = (x : NumberField.RingOfIntegers K) * (y : NumberField.RingOfIntegers K) ∧
          f (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
            Submodule.Quotient.mk z) := by
    intro I hIbot
    have hI : I ≠ 0 := by simpa using hIbot
    have hpos : 0 < I.absNorm :=
      Nat.pos_of_ne_zero (fun h => hI (by simpa using Ideal.absNorm_eq_zero_iff.mp h))
    have hle : ∀ n : ℕ, I ^ (n + 1) ≤ I ^ n := fun n =>
      Ideal.dvd_iff_le.mp ⟨I, pow_succ I n⟩
    have hcardQ : ∀ k : ℕ, Nat.card (NumberField.RingOfIntegers K ⧸ I ^ k) = I.absNorm ^ k := by
      intro k
      haveI : Finite (NumberField.RingOfIntegers K ⧸ I ^ k) :=
        Ideal.finiteQuotientOfFreeOfNeBot _ (by simpa using pow_ne_zero k hI)
      haveI : Fintype (NumberField.RingOfIntegers K ⧸ I ^ k) := Fintype.ofFinite _
      have h1 : Nat.card (NumberField.RingOfIntegers K ⧸ I ^ k) = (I ^ k).absNorm := by
        rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
      rw [h1, map_pow]
    have hequiv : ∀ n : ℕ,
        (↥(I ^ n) ⧸ Submodule.comap (I ^ n).subtype (I ^ (n + 1))) ≃ₗ[NumberField.RingOfIntegers K]
          ↥(Submodule.map (I ^ (n + 1)).mkQ (I ^ n)) := by
      intro n
      set f : ↥(I ^ n) →ₗ[NumberField.RingOfIntegers K] (NumberField.RingOfIntegers K ⧸ I ^ (n + 1)) :=
        (I ^ (n + 1)).mkQ ∘ₗ (I ^ n).subtype with hf
      have hker : LinearMap.ker f = Submodule.comap (I ^ n).subtype (I ^ (n + 1)) := by
        ext x
        simp [hf, Submodule.Quotient.mk_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
      have hrange : LinearMap.range f = Submodule.map (I ^ (n + 1)).mkQ (I ^ n) := by
        rw [hf, LinearMap.range_comp, Submodule.range_subtype]
      exact (LinearEquiv.cast (by rw [hker])).trans
        (f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange))
    have hfinP : ∀ n : ℕ,
        Finite (↥(I ^ n) ⧸ Submodule.comap (I ^ n).subtype (I ^ (n + 1))) := by
      intro n
      haveI : Finite (NumberField.RingOfIntegers K ⧸ I ^ (n + 1)) :=
        Ideal.finiteQuotientOfFreeOfNeBot _ (by
          simpa using pow_ne_zero (n + 1) hI)
      exact Finite.of_equiv _ (hequiv n).toEquiv.symm
    have htower : ∀ n : ℕ, Nat.card (NumberField.RingOfIntegers K ⧸ I ^ (n + 1)) =
        Nat.card (NumberField.RingOfIntegers K ⧸ I ^ n) *
          Nat.card (↥(I ^ n) ⧸ Submodule.comap (I ^ n).subtype (I ^ (n + 1))) := by
      intro n
      haveI : Finite (NumberField.RingOfIntegers K ⧸ I ^ (n + 1)) :=
        Ideal.finiteQuotientOfFreeOfNeBot _ (by
          simpa using pow_ne_zero (n + 1) hI)
      have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
        (Submodule.map (I ^ (n + 1)).mkQ (I ^ n)).toAddSubgroup
      have e1 : ((NumberField.RingOfIntegers K ⧸ I ^ (n + 1)) ⧸
            (Submodule.map (I ^ (n + 1)).mkQ (I ^ n)).toAddSubgroup) ≃
          ((NumberField.RingOfIntegers K ⧸ I ^ (n + 1)) ⧸ Submodule.map (I ^ (n + 1)).mkQ (I ^ n)) :=
        Equiv.refl _
      have e2 : ↥(Submodule.map (I ^ (n + 1)).mkQ (I ^ n)).toAddSubgroup ≃
          ↥(Submodule.map (I ^ (n + 1)).mkQ (I ^ n)) := Equiv.refl _
      rw [Nat.card_congr e1, Nat.card_congr e2,
        Nat.card_congr (Submodule.quotientQuotientEquivQuotient
          (I ^ (n + 1)) (I ^ n) (hle n)).toEquiv,
        ← Nat.card_congr (hequiv n).toEquiv] at h1
      exact h1
    have hcardP : ∀ n : ℕ,
        Nat.card (↥(I ^ n) ⧸ Submodule.comap (I ^ n).subtype (I ^ (n + 1))) = I.absNorm := by
      intro n
      have h1 := htower n
      rw [hcardQ (n + 1), hcardQ n, pow_succ] at h1
      exact Nat.mul_left_cancel (pow_pos hpos n) h1.symm
    have hann : ∀ (n : ℕ) (a : NumberField.RingOfIntegers K),
        (∀ q : (↥(I ^ n) ⧸ Submodule.comap (I ^ n).subtype (I ^ (n + 1))), a • q = 0) ↔
          a ∈ I := by
      intro n a
      constructor
      · intro h
        have hpoint : ∀ y ∈ I ^ n, a * y ∈ I ^ (n + 1) := by
          intro y hy
          have h2 := h (Submodule.Quotient.mk ⟨y, hy⟩)
          rw [← Submodule.mkQ_apply, ← map_smul, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero] at h2
          have h3 : (a • (⟨y, hy⟩ : ↥(I ^ n)) : NumberField.RingOfIntegers K) ∈ I ^ (n + 1) := h2
          simpa using h3
        have hle2 : I ^ n * Ideal.span {a} ≤ I ^ (n + 1) := by
          rw [pow_succ] at hpoint
          rw [mul_comm (I ^ n) (Ideal.span {a}), pow_succ]
          refine Ideal.mul_le.mpr (fun r hr s hs => ?_)
          obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hr
          rw [show a * t * s = t * (a * s) by ring]
          exact Ideal.mul_mem_left _ _ (hpoint s hs)
        rw [pow_succ] at hle2
        have hdvd : I ∣ Ideal.span {a} :=
          (mul_dvd_mul_iff_left (pow_ne_zero n hI)).mp
            (Ideal.dvd_iff_le.mpr hle2)
        exact Ideal.dvd_iff_le.mp hdvd (Ideal.subset_span (Set.mem_singleton a))
      · intro ha q
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        rw [← Submodule.mkQ_apply, ← map_smul, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        have h2 : a * (x : NumberField.RingOfIntegers K) ∈ I ^ (n + 1) := by
          rw [pow_succ']
          exact Ideal.mul_mem_mul ha x.2
        have h3 : (a • x : NumberField.RingOfIntegers K) ∈ I ^ (n + 1) := by simpa using h2
        exact h3
    have hzero : ∀ (n : ℕ), I = ⊤ →
        ∀ q : (↥(I ^ n) ⧸ Submodule.comap (I ^ n).subtype (I ^ (n + 1))), q = 0 := by
      intro n htop q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [Submodule.Quotient.mk_eq_zero]
      have htop2 : I ^ (n + 1) = ⊤ := by
        rw [htop]
        simp
      have h2 : (x : NumberField.RingOfIntegers K) ∈ I ^ (n + 1) := by
        rw [htop2]
        exact Submodule.mem_top
      exact h2
    have hnontriv : ∀ n : ℕ,
        (∃ q : (↥(I ^ n) ⧸ Submodule.comap (I ^ n).subtype (I ^ (n + 1))), q ≠ 0) ↔
          I ≠ ⊤ := by
      intro n
      constructor
      · rintro ⟨q, hq⟩ htop
        exact hq (hzero n htop q)
      · intro htop
        have hne2 : I ^ (n + 1) ≠ I ^ n := by
          intro heq
          apply htop
          have h1 : I ^ n * I = I ^ n * ⊤ := by
            rw [← pow_succ, heq, Ideal.mul_top]
          exact mul_left_cancel₀ (pow_ne_zero n hI) h1
        have hlt : I ^ (n + 1) < I ^ n := lt_of_le_of_ne (hle n) hne2
        obtain ⟨y, hy, hyn⟩ := IsConcreteLE.exists_of_lt hlt
        exact ⟨Submodule.Quotient.mk ⟨y, hy⟩, by
          rw [Ne, Submodule.Quotient.mk_eq_zero]
          exact fun hmem => hyn hmem⟩
    refine ⟨fun n => ⟨hfinP n, hcardP n, inferInstance, inferInstance, hann n,
      hnontriv n, ⟨fun hsub => by
        by_contra htop
        obtain ⟨q, hq⟩ := (hnontriv n).mpr htop
        exact hq (Subsingleton.elim q 0), fun htop =>
        ⟨fun x y => by rw [hzero n htop x, hzero n htop y]⟩⟩,
      ⟨(Submodule.comap (I ^ n).subtype (I ^ (n + 1))).mkQ, Submodule.mkQ_surjective _,
        fun x => by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact Iff.rfl⟩,
      ⟨Ideal.Quotient.factor (hle n), fun q => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
        exact ⟨Ideal.Quotient.mk (I ^ (n + 1)) x, rfl⟩, fun q => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
        constructor
        · intro h
          have hx : x ∈ I ^ n := by
            have h2 : Ideal.Quotient.mk (I ^ n) x = 0 := h
            exact (Ideal.Quotient.eq_zero_iff_mem).mp h2
          exact ⟨x, hx, rfl⟩
        · rintro ⟨y, hy, hxy⟩
          have h2 : Ideal.Quotient.mk (I ^ (n + 1)) x =
              Ideal.Quotient.mk (I ^ (n + 1)) y := hxy
          have hsub : x - y ∈ I ^ (n + 1) :=
            (Ideal.Quotient.mk_eq_mk_iff_sub_mem x y).mp h2
          show Ideal.Quotient.mk (I ^ n) x = 0
          have hmk : Ideal.Quotient.mk (I ^ n) x =
              Ideal.Quotient.mk (I ^ n) y :=
            (Ideal.Quotient.mk_eq_mk_iff_sub_mem x y).mpr (hle n hsub)
          rw [hmk]
          exact (Ideal.Quotient.eq_zero_iff_mem).mpr hy⟩,
      htower n⟩, ?_⟩
    intro m n
    have hmem : ∀ (x : ↥(I ^ m)) (y : ↥(I ^ n)),
        (x : NumberField.RingOfIntegers K) * (y : NumberField.RingOfIntegers K) ∈ I ^ (m + n) := fun x y => by
      rw [pow_add]
      exact Ideal.mul_mem_mul x.2 y.2
    set B : ↥(I ^ m) →ₗ[NumberField.RingOfIntegers K] ↥(I ^ n) →ₗ[NumberField.RingOfIntegers K]
        (↥(I ^ (m + n)) ⧸ Submodule.comap (I ^ (m + n)).subtype (I ^ (m + n + 1))) :=
      LinearMap.mk₂ (NumberField.RingOfIntegers K)
        (fun x y => (Submodule.comap (I ^ (m + n)).subtype (I ^ (m + n + 1))).mkQ
          ⟨(x : NumberField.RingOfIntegers K) * (y : NumberField.RingOfIntegers K), hmem x y⟩)
        (fun x1 x2 y => by
          rw [← map_add]
          congr 1
          ext
          simp only [Submodule.coe_add]
          ring)
        (fun a x y => by
          rw [← map_smul]
          congr 1
          ext
          simp only [Submodule.coe_smul, smul_eq_mul]
          ring)
        (fun x y1 y2 => by
          rw [← map_add]
          congr 1
          ext
          simp only [Submodule.coe_add]
          ring)
        (fun a x y => by
          rw [← map_smul]
          congr 1
          ext
          simp only [Submodule.coe_smul, smul_eq_mul]
          ring) with hB
    have hBapply : ∀ (x : ↥(I ^ m)) (y : ↥(I ^ n)),
        B x y = Submodule.Quotient.mk ⟨(x : NumberField.RingOfIntegers K) * (y : NumberField.RingOfIntegers K), hmem x y⟩ :=
      fun x y => by rw [hB]; simp [LinearMap.mk₂_apply, Submodule.mkQ_apply]
    have hvanishR : ∀ x : ↥(I ^ m),
        Submodule.comap (I ^ n).subtype (I ^ (n + 1)) ≤ LinearMap.ker (B x) := by
      intro x y hy
      show B x y = 0
      rw [hBapply, Submodule.Quotient.mk_eq_zero]
      have hy2 : (y : NumberField.RingOfIntegers K) ∈ I ^ (n + 1) := hy
      have h2 : (x : NumberField.RingOfIntegers K) * (y : NumberField.RingOfIntegers K) ∈ I ^ (m + (n + 1)) := by
        rw [pow_add]
        exact Ideal.mul_mem_mul x.2 hy2
      have h3 : (x : NumberField.RingOfIntegers K) * (y : NumberField.RingOfIntegers K) ∈ I ^ (m + n + 1) := by
        rwa [show m + (n + 1) = m + n + 1 by ring] at h2
      exact h3
    set φ : ↥(I ^ m) →ₗ[NumberField.RingOfIntegers K]
        ((↥(I ^ n) ⧸ Submodule.comap (I ^ n).subtype (I ^ (n + 1))) →ₗ[NumberField.RingOfIntegers K]
          (↥(I ^ (m + n)) ⧸ Submodule.comap (I ^ (m + n)).subtype (I ^ (m + n + 1)))) :=
      ⟨⟨fun x => Submodule.liftQ _ (B x) (hvanishR x), fun x1 x2 => by
           ext y
           show Submodule.liftQ _ (B (x1 + x2)) (hvanishR (x1 + x2))
               (Submodule.Quotient.mk y) = _
           rw [Submodule.liftQ_apply, map_add]
           rfl⟩, fun a x => by
           ext y
           show Submodule.liftQ _ (B (a • x)) (hvanishR (a • x))
               (Submodule.Quotient.mk y) = _
           rw [Submodule.liftQ_apply, map_smul]
           rfl⟩ with hφ
    have hvanishL : Submodule.comap (I ^ m).subtype (I ^ (m + 1)) ≤
        LinearMap.ker φ := by
      intro x hx
      show φ x = 0
      ext y
      show Submodule.liftQ _ (B x) (hvanishR x) (Submodule.Quotient.mk y) = 0
      rw [Submodule.liftQ_apply, hBapply, Submodule.Quotient.mk_eq_zero]
      have hx2 : (x : NumberField.RingOfIntegers K) ∈ I ^ (m + 1) := hx
      have h2 : (x : NumberField.RingOfIntegers K) * (y : NumberField.RingOfIntegers K) ∈ I ^ (m + 1 + n) := by
        rw [pow_add]
        exact Ideal.mul_mem_mul hx2 y.2
      have h3 : (x : NumberField.RingOfIntegers K) * (y : NumberField.RingOfIntegers K) ∈ I ^ (m + n + 1) := by
        rwa [show m + 1 + n = m + n + 1 by ring] at h2
      exact h3
    refine ⟨Submodule.liftQ _ φ hvanishL, fun x y => ?_⟩
    refine ⟨⟨(x : NumberField.RingOfIntegers K) * (y : NumberField.RingOfIntegers K), hmem x y⟩, rfl, ?_⟩
    rw [Submodule.liftQ_apply]
    show Submodule.liftQ _ (B x) (hvanishR x) (Submodule.Quotient.mk y) = _
    rw [Submodule.liftQ_apply, hBapply]
  obtain ⟨h1, h2⟩ := hmain Δmin hbot
  exact ⟨hbot, Ideal.finiteQuotientOfFreeOfNeBot Δmin hbot, h1, h2⟩
