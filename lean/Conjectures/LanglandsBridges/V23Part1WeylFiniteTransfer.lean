import Mathlib

theorem Conjectures.LanglandsBridges.V23Part1WeylFiniteTransfer : (by
  classical
  exact
    ∀ (n : ℕ) (W : Type) [Group W] [Fintype W] (H : Subgroup W),
      let X := Multiplicative (Fin n → ℤ)
      let R := MonoidAlgebra ℂ X
      ∀ (σ : W →* MulAut X) (A B : Subalgebra ℂ R),
        (∀ x, Iff (x ∈ A) (∀ w, MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom x = x)) →
        (∀ x, Iff (x ∈ B) (∀ w : H, MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w.val).toMonoidHom x = x)) →
        ∃ i : A →ₐ[ℂ] B, (∀ x, (i x).val = x.val) ∧
          (∃ S : Finset B, ∀ b : B, ∃ c : B → A, b = ∑ y ∈ S, i (c y) * y) ∧
          ∀ I : Ideal A, FiniteDimensional ℂ (A ⧸ I) →
            FiniteDimensional ℂ (B ⧸ Ideal.map i.toRingHom I)) := by
  classical
  intro n W _ _ H X R σ A B hA hB
  have quo : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]
      [Module.Finite A B] (I : Ideal A), FiniteDimensional ℂ (A ⧸ I) → FiniteDimensional ℂ (B ⧸ Ideal.map (algebraMap A B) I) := by
    intro A B _ _ _ _ _ _ _ I hI
    let J : Ideal B := Ideal.map (algebraMap A B) I
    change FiniteDimensional ℂ (B ⧸ J)
    letI alg1 : Algebra (A ⧸ I) (B ⧸ J) := Ideal.Quotient.algebraQuotientMapQuotient
    have tw1 : IsScalarTower A (A ⧸ I) (B ⧸ J) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have tw2 : IsScalarTower ℂ (A ⧸ I) (B ⧸ J) := IsScalarTower.of_algebraMap_eq fun z => by
      change Ideal.Quotient.mk J (algebraMap ℂ B z) = Ideal.Quotient.mk J (algebraMap A B (algebraMap ℂ A z))
      rw [← IsScalarTower.algebraMap_apply]
    have f1 : Module.Finite A (B ⧸ J) := Module.Finite.of_surjective (Ideal.Quotient.mkₐ A J).toLinearMap Ideal.Quotient.mk_surjective
    have f2 : Module.Finite (A ⧸ I) (B ⧸ J) := Module.Finite.of_restrictScalars_finite A (A ⧸ I) (B ⧸ J)
    exact Module.Finite.trans (A ⧸ I) (B ⧸ J)
  letI act : MulSemiringAction W R :=
    { smul := fun w x => MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom x
      one_smul := fun x => by
        change MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ 1).toMonoidHom x = x
        have : MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ 1).toMonoidHom = AlgHom.id ℂ R := by
          refine MonoidAlgebra.algHom_ext (fun a => ?_) (Subsingleton.elim _ _)
          simp
          rfl
        rw [this]; rfl
      mul_smul := fun w v x => by
        change MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ (w * v)).toMonoidHom x =
          MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom (MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ v).toMonoidHom x)
        have : MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ (w * v)).toMonoidHom =
            (MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom).comp (MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ v).toMonoidHom) := by
          refine MonoidAlgebra.algHom_ext (fun a => ?_) (Subsingleton.elim _ _)
          simp
        rw [this]; rfl
      smul_zero := fun w => map_zero (MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom)
      smul_add := fun w => map_add (MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom)
      smul_one := fun w => map_one (MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom)
      smul_mul := fun w => map_mul (MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom) }
  have hsd : ∀ (w : W) (x : R), w • x = MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom x := fun _ _ => rfl
  have hA' : ∀ x : R, x ∈ A ↔ ∀ w : W, w • x = x := hA
  have hB' : ∀ x : R, x ∈ B ↔ ∀ w : H, w.val • x = x := hB
  have hAB : A ≤ B := fun x hx => (hB' x).mpr fun w => (hA' x).mp hx w.val
  have hinv : Algebra.IsInvariant A R W := ⟨fun b hb => ⟨⟨b, (hA' b).mpr hb⟩, rfl⟩⟩
  have hint : Algebra.IsIntegral A R := Algebra.IsInvariant.isIntegral A R W
  have hfg : Monoid.FG X := by
    have h1 : AddGroup.FG (Fin n → ℤ) := Module.Finite.iff_addGroup_fg.mp inferInstance
    have h2 : AddMonoid.FG (Fin n → ℤ) := AddGroup.fg_iff_addMonoid_fg.mp h1
    infer_instance
  have hft : Algebra.FiniteType ℂ R := inferInstance
  have hft' : Algebra.FiniteType A R := Algebra.FiniteType.of_restrictScalars_finiteType ℂ A R
  have hfin : Module.Finite A R := Algebra.IsIntegral.finite
  let i : A →ₐ[ℂ] B := Subalgebra.inclusion hAB
  letI algAB : Algebra A B := i.toRingHom.toAlgebra
  have tw : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq fun z => (i.commutes z).symm
  have hc : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsm : ∀ (w : W) (z : ℂ) (x : R), w • (z • x) = z • (w • x) := fun w z x =>
    map_smul (MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom) z x
  let E : R → R := fun x => (Fintype.card H : ℂ)⁻¹ • ∑ h : H, h.val • x
  have hE : ∀ x, E x ∈ B := fun x => (hB' _).mpr fun w => by
    simp only [E]
    rw [hsm, Finset.smul_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft w) _ _ fun h => ?_
    rw [← mul_smul]; rfl
  let Eb : R →ₗ[A] B :=
    { toFun := fun x => ⟨E x, hE x⟩
      map_add' := fun x y => Subtype.ext (by
        change E (x + y) = E x + E y
        simp only [E, smul_add, Finset.sum_add_distrib])
      map_smul' := fun a x => Subtype.ext (by
        change E (a.val * x) = a.val * E x
        simp only [E]
        rw [mul_smul_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [smul_mul', (hA' a.val).mp a.2]) }
  have hEs : Function.Surjective Eb := fun b => ⟨b.val, Subtype.ext (by
    change E b.val = b.val
    simp only [E]
    rw [Finset.sum_congr rfl fun h _ => (hB' b.val).mp b.2 h, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hc, one_smul])⟩
  have hBfin : Module.Finite A B := Module.Finite.of_surjective Eb hEs
  refine ⟨i, fun _ => rfl, ?_, fun I hI => ?_⟩
  · obtain ⟨S, hS⟩ := hBfin.fg_top
    refine ⟨S, fun b => ?_⟩
    have hb : b ∈ Submodule.span A (S : Set B) := by rw [hS]; trivial
    obtain ⟨f, _, hf⟩ := Submodule.mem_span_finset.mp hb
    exact ⟨f, hf.symm⟩
  · exact quo A B I hI
