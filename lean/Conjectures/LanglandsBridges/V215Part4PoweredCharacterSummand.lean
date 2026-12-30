import Mathlib

theorem Conjectures.LanglandsBridges.V215Part4PoweredCharacterSummand : (by
  classical
  exact
    ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A]
      [Algebra (MvPolynomial (Fin n) ℂ) A]
      [IsScalarTower ℂ (MvPolynomial (Fin n) ℂ) A]
      [Module.Finite (MvPolynomial (Fin n) ℂ) A] (χ : A →ₐ[ℂ] ℂ)
      (m : Fin n → ℕ), (∀ i, 0 < m i) →
      let h := fun i => algebraMap (MvPolynomial (Fin n) ℂ) A (MvPolynomial.X i)
      let I : Ideal A := Ideal.span (Set.range fun i =>
        (h i - algebraMap ℂ A (χ (h i))) ^ (m i))
      let Q := A ⧸ I
      FiniteDimensional ℂ Q ∧
      ∃ e : Q, e * e = e ∧ e ≠ 0 ∧
        ∀ a : A, (χ a = 0 ↔ IsNilpotent (e * Ideal.Quotient.mk I a))) := by
  classical
  intro n A _ _ _ _ _ χ m hm h I Q
  let π := Ideal.Quotient.mkₐ ℂ I
  let P := MvPolynomial (Fin n) ℂ
  let f : P →ₐ[ℂ] Q := π.comp (IsScalarTower.toAlgHom ℂ P A)
  have hfin : Module.Finite ℂ f.range := by
    have he : f.range = Algebra.adjoin ℂ (Set.range (fun i => π (h i))) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      have hfe : f = MvPolynomial.aeval (fun i => π (h i)) := by
        ext i
        rw [MvPolynomial.aeval_X]
        rfl
      rw [hfe]
    rw [he]
    apply Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _)
    rintro _ ⟨i, rfl⟩
    have hp : (π (h i) - algebraMap ℂ Q (χ (h i)))^(m i) = 0 := by
      rw [← π.commutes, ← map_sub, ← map_pow]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span ⟨i,rfl⟩)
    have hi := IsIntegral.of_pow (R := ℂ) (hm i)
      (show IsIntegral ℂ ((π (h i) - algebraMap ℂ Q (χ (h i)))^(m i)) by rw [hp]; exact isIntegral_zero)
    simpa using hi.add (show IsIntegral ℂ (algebraMap ℂ Q (χ (h i))) from isIntegral_algebraMap)
  have hq : Module.Finite f.range Q := by
    apply RingHom.finite_algebraMap.mp
    apply RingHom.Finite.of_comp_finite (f := f.rangeRestrict.toRingHom)
    change ((Ideal.Quotient.mk I).comp (algebraMap P A)).Finite
    exact (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp
      (RingHom.finite_algebraMap.mpr inferInstance)
  have hfd : FiniteDimensional ℂ Q := Module.Finite.trans f.range Q
  refine ⟨hfd, ?_⟩
  have hk : I ≤ RingHom.ker χ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_pow, map_sub, χ.commutes]
    change (χ (h i) - χ (h i)) ^ m i = 0
    rw [sub_self, zero_pow (hm i).ne']
  let ψ : Q →+* ℂ := Ideal.Quotient.lift I χ.toRingHom (fun _ ha => hk ha)
  let J := RingHom.ker ψ
  have : IsArtinianRing Q := isArtinian_of_tower ℂ inferInstance
  have : IsNoetherianRing Q := isNoetherian_of_tower ℂ inferInstance
  obtain ⟨l, hl⟩ := IsArtinian.monotone_stabilizes ⟨(J ^ ·), @Ideal.pow_le_pow_right _ _ _⟩
  have hd : IsIdempotentElem (J ^ (l+1)) := by
    change J^(l+1) * J^(l+1) = _
    rw [← pow_add]
    exact (hl _ (show l ≤ l+1+(l+1) by omega)).symm.trans (hl _ l.le_succ)
  obtain ⟨d, hdd, hjs⟩ := (Ideal.isIdempotentElem_iff_of_fg _
    (Ideal.fg_of_isNoetherianRing _)).mp hd
  have hd0 : ψ d = 0 := by
    apply RingHom.mem_ker.mp
    apply (show J^(l+1) ≤ J from Ideal.pow_le_self (by omega))
    rw [hjs]
    exact Submodule.mem_span_singleton_self _
  have he : ψ (1-d) = 1 := by rw [map_sub, map_one, hd0, sub_zero]
  have he2 : (1-d) * (1-d) = 1-d := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hdd.eq, sub_self, sub_zero]
  refine ⟨1-d,he2,fun h => one_ne_zero (he.symm.trans ((congrArg ψ h).trans (map_zero ψ))), ?_⟩
  intro a
  constructor
  · intro ha
    have hmem : (π a)^(l+1) ∈ J^(l+1) := Ideal.pow_mem_pow
      (show π a ∈ J from ha) _
    rw [hjs] at hmem
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton'.mp hmem
    refine ⟨l+1, ?_⟩
    change ((1-d) * π a)^(l+1) = 0
    rw [mul_pow, ← hz, (show IsIdempotentElem (1-d) from he2).pow_succ_eq,
      mul_left_comm, sub_mul, one_mul, hdd.eq, sub_self, mul_zero]
  · intro ha
    have ha' := isNilpotent_iff_eq_zero.mp (ha.map ψ)
    rw [map_mul, he, one_mul] at ha'
    exact ha'

