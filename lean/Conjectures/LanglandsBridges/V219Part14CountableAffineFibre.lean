import Mathlib

theorem Conjectures.LanglandsBridges.V219Part14CountableAffineFibre : (by
  classical
  exact
    ∀ (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A],
      Countable (A →ₐ[ℂ] ℂ) →
      FiniteDimensional ℂ A ∧ Finite (A →ₐ[ℂ] ℂ)) := by
  classical
  intro A _ _ _ hc
  suffices Module.Finite ℂ A from ⟨this, inferInstance⟩
  cases subsingleton_or_nontrivial A with
  | inl h => exact Module.Finite.of_finite
  | inr h =>
    obtain ⟨n,g,hg,hfin⟩ := exists_finite_inj_algHom_of_fg ℂ A
    let P := MvPolynomial (Fin n) ℂ
    let : Algebra P A := g.toAlgebra
    have : Module.Finite P A := hfin
    have : IsScalarTower ℂ P A := IsScalarTower.of_algebraMap_eq fun z => (g.commutes z).symm
    have extend (χ : P →ₐ[ℂ] ℂ) : ∃ f : A →ₐ[ℂ] ℂ, ∀ p : P, χ p = f (g p) := by
      have hk : (⊥ : Ideal A).under P ≤ RingHom.ker χ := by
        intro a ha
        have hv : g a = 0 := Ideal.mem_bot.mp ((Ideal.mem_under P _).mp ha)
        have he : a = 0 := hg (hv.trans (map_zero g).symm)
        simp [he]
      have hprime := RingHom.ker_isPrime χ
      obtain ⟨Q,_,hQ,hker⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker χ) ⊥ hk
      let j := Ideal.Quotient.mk Q
      have hj (p : P) : algebraMap ℂ (A ⧸ Q) (χ p) = j (g p) := by
        have hmem : p - algebraMap ℂ P (χ p) ∈ Q.under P := by
          rw [hker, RingHom.mem_ker, map_sub, χ.commutes]
          simp
        have hm : g (p - algebraMap ℂ P (χ p)) ∈ Q := (Ideal.mem_under P Q).mp hmem
        rw [map_sub,g.commutes] at hm
        have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
        rw [map_sub,sub_eq_zero] at h0
        exact h0.symm
      have hi : Algebra.IsIntegral ℂ (A ⧸ Q) := by
        constructor
        intro x
        obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
        exact IsIntegral.map_of_comp_eq χ.toRingHom j (RingHom.ext hj)
          (Algebra.IsIntegral.isIntegral (R := P) r)
      let e := AlgEquiv.ofBijective (Algebra.ofId ℂ (A ⧸ Q))
        IsAlgClosed.algebraMap_bijective_of_isIntegral
      refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ Q),fun p => ?_⟩
      change χ p = e.symm (j (g p))
      exact (e.symm_apply_eq.mpr (hj p).symm).symm
    have : IsEmpty (Fin n) := by
      constructor
      intro i
      have sur : Function.Surjective (fun f : A →ₐ[ℂ] ℂ => f (g (MvPolynomial.X i))) := by
        intro z
        obtain ⟨f,hf⟩ := extend (MvPolynomial.aeval (fun _ => z))
        exact ⟨f, (hf (MvPolynomial.X i)).symm.trans (MvPolynomial.aeval_X _ _)⟩
      have : Countable ℂ := sur.countable
      exact not_countable (Complex.ofReal_injective.countable)
    have : Module.Finite ℂ P :=
      Module.Finite.equiv (MvPolynomial.isEmptyAlgEquiv ℂ (Fin n)).symm.toLinearEquiv
    exact Module.Finite.trans P A
