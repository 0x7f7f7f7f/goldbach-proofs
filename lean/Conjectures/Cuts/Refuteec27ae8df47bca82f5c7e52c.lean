import Mathlib

theorem Conjectures.Cuts.Refuteec27ae8df47bca82f5c7e52c : ¬ (by
  classical
  exact

    ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A]
      [Algebra R A] [IsScalarTower ℂ R A] (x : A),
      AlgebraicGeometry.IsProper (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap R A))) →
      (∃ q : Polynomial R, q.Monic ∧ 0 < q.natDegree ∧
        ∀ χ : A →ₐ[ℂ] ℂ,
          Polynomial.eval₂ (χ.toRingHom.comp (algebraMap R A)) (χ x) q = 0) ∧
      ∀ b : R →ₐ[ℂ] ℂ, Set.Finite {χ : A →ₐ[ℂ] ℂ |
        ∀ r, χ (algebraMap R A r) = b r}) := by
  classical
  intro h
  let R := ℂ ⧸ (⊤ : Ideal ℂ)
  haveI : Subsingleton R := by
    constructor
    intro x y
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Ideal.Quotient.eq.mpr (by trivial)
  have hp : AlgebraicGeometry.IsProper
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap R R))) := by
    change AlgebraicGeometry.IsProper
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (RingHom.id R)))
    rw [CommRingCat.ofHom_id,AlgebraicGeometry.Spec.map_id]
    infer_instance
  obtain ⟨q,_,hq,_⟩ := (h R R 0 hp).1
  rw [Subsingleton.elim q 0,Polynomial.natDegree_zero] at hq
  exact Nat.lt_irrefl _ hq
