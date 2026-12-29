import Mathlib
import Conjectures.LanglandsBridges.SymmetricConeConormal
import Conjectures.LanglandsBridges.SymmetricCriticalEtaleSplitting.Part002

theorem Conjectures.LanglandsBridges.SymmetricCriticalEtaleSplitting : (by
  classical
  exact
    ∀ (R U A C W k : Type)
      [CommRing R] [CommRing U] [CommRing A] [CommRing C] [CommRing W]
      [Field k] [IsAlgClosed k] [Algebra R U] [Algebra U A]
      [Algebra R A] [IsScalarTower R U A] [Algebra R C]
      [Algebra.Smooth R U] [Algebra.Smooth U A] [Algebra.Smooth R C]
      (f H : A) (r e : ℕ),
      IsUnit (2 : R) →
      let I := Fin (r+1) ⊕ (Fin e × Fin 6)
      let P := MvPolynomial I C
      let variableAt := fun {L : Type} [CommRing L] (i : I) =>
        (MvPolynomial.X i : MvPolynomial I L)
      let mat := fun {L : Type} [CommRing L] (j : Fin e) =>
        let v := fun a : Fin 6 => variableAt (L := L) (Sum.inr (j,a))
        (!![v 0,v 3,v 4; v 3,v 1,v 5; v 4,v 5,v 2] :
          Matrix (Fin 3) (Fin 3) (MvPolynomial I L))
      let J : Ideal P := Ideal.span {u : P |
        ∃ (i : Fin e) (a b : Fin 3), u = (mat (L := C) i).adjugate a b}
      let crit : Ideal A :=
        Ideal.span (Set.range (fun D : Derivation U A A => D f))
      ∀ (p : A →+* W) (h : U →ₐ[R] C)
        (q : (P ⧸ J) →+* W) (x : W →+* k),
        Function.Surjective p → RingHom.ker p = crit →
        RingHom.Etale q →
        let z := q.comp (Ideal.Quotient.mk J)
        (∀ u, p (algebraMap U A u) = z (MvPolynomial.C (h u))) →
        p f = 0 →
        p H = z (variableAt (L := C) (Sum.inl 0)) →
        (∀ i, x (z (variableAt (L := C) i)) = 0) →
        (∃ (n : ℕ) (a : Fin n → C) (b : Fin n → U),
          ∀ D : Derivation R A A,
            p (D f) = ∑ i, z (MvPolynomial.C (a i)) *
              p (D (algebraMap U A (b i)))) →
        ∃ (L Y : Type) (_ : CommRing L) (_ : CommRing Y)
          (v : U →+* L) (α : A →+* Y) (β : MvPolynomial I L →+* Y)
          (y : Y →+* k) (g : L),
          RingHom.Smooth v ∧ RingHom.Etale α ∧ RingHom.Etale β ∧
          (∀ u, α (algebraMap U A u) = β (MvPolynomial.C (v u))) ∧
          (∀ a, y (α a) = x (p a)) ∧
          (∀ i, y (β (variableAt (L := L) i)) = 0) ∧
          α H = β (variableAt (L := L) (Sum.inl 0)) ∧
          α f = β ((MvPolynomial.C g : MvPolynomial I L) +
            ∑ i : Fin e, (mat (L := L) i).det)) := by
  exact Cut62.finish (@Cut62.correct)
