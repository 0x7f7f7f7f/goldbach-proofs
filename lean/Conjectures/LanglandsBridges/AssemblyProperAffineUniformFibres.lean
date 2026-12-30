import Mathlib

theorem Conjectures.LanglandsBridges.AssemblyProperAffineUniformFibres : (by
  classical
  exact
    ∀ (R A : Type) [CommRing R] [Nontrivial R] [CommRing A]
      [Algebra ℂ R] [Algebra ℂ A] [Algebra R A] [IsScalarTower ℂ R A],
      AlgebraicGeometry.IsProper (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap R A))) →
      (∀ x : A, ∃ q : Polynomial R, q.Monic ∧ 0 < q.natDegree ∧
        Polynomial.aeval x q = 0) ∧
      ∃ N : ℕ, ∀ b : R →ₐ[ℂ] ℂ,
        let S := {χ : A →ₐ[ℂ] ℂ | ∀ r, χ (algebraMap R A r) = b r}
        S.Finite ∧ S.ncard ≤ N) := by
  classical
  intro R A _ _ _ _ _ _ _ hp
  have hfin : (algebraMap R A).Finite := by
    have h1 : AlgebraicGeometry.IsFinite (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap R A))) :=
      AlgebraicGeometry.IsFinite.iff_isProper_and_isAffineHom.mpr ⟨hp, inferInstance⟩
    exact (AlgebraicGeometry.IsFinite.SpecMap_iff _).mp h1
  have hmf : Module.Finite R A := RingHom.finite_algebraMap.mp hfin
  refine ⟨fun x => ?_, ?_⟩
  · obtain ⟨q, hq, hq0⟩ := Algebra.IsIntegral.isIntegral (R := R) x
    refine ⟨q * Polynomial.X, hq.mul Polynomial.monic_X, ?_, ?_⟩
    · rw [hq.natDegree_mul Polynomial.monic_X, Polynomial.natDegree_X]; exact Nat.succ_pos _
    · have h1 : Polynomial.aeval x q = 0 := hq0
      rw [map_mul, h1, zero_mul]
  · obtain ⟨n, a, ha⟩ := Module.Finite.exists_fin (R := R) (M := A)
    refine ⟨n, fun b => ?_⟩
    intro S
    let v : S → Fin n → ℂ := fun χ i => χ.1 (a i)
    have hv : LinearIndependent ℂ v := by
      rw [linearIndependent_iff']
      intro s g hg
      have hz : ∀ x : A, ∑ χ ∈ s, g χ * χ.1 x = 0 := by
        intro x
        have hx : x ∈ Submodule.span R (Set.range a) := ha ▸ Submodule.mem_top
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨i, rfl⟩ := hx
          have h1 := congrFun hg i
          rw [Finset.sum_apply] at h1
          exact h1
        | zero => exact Finset.sum_eq_zero fun χ _ => by rw [map_zero, mul_zero]
        | add x y _ _ h1 h2 =>
          simp only [map_add, mul_add, Finset.sum_add_distrib]
          rw [h1, h2, zero_add]
        | smul r x _ h1 =>
          have h2 : ∀ χ ∈ s, g χ * χ.1 (r • x) = b r * (g χ * χ.1 x) := fun χ _ => by
            rw [Algebra.smul_def, map_mul, χ.2 r]; ring
          rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, h1, mul_zero]
      have hli : LinearIndependent ℂ (fun χ : S => ((χ.1 : A →* ℂ) : A → ℂ)) :=
        (linearIndependent_monoidHom A ℂ).comp (fun χ : S => (χ.1 : A →* ℂ)) fun χ ψ h =>
          Subtype.ext (AlgHom.ext fun x => DFunLike.congr_fun h x)
      refine linearIndependent_iff'.mp hli s g ?_
      funext x
      rw [Finset.sum_apply]
      exact hz x
    haveI : Finite S := hv.finite_of_isNoetherian
    haveI : Fintype S := Fintype.ofFinite S
    refine ⟨Set.toFinite S, ?_⟩
    have h1 := hv.fintype_card_le_finrank
    rw [Module.finrank_fin_fun] at h1
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact h1
