import Mathlib

theorem Conjectures.LanglandsBridges.V219Part9ContractedComponentZero : (by
  classical
  exact
    ∀ (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
      (h : A →ₐ[ℂ] Polynomial A) (z : A) (P : Ideal A),
      (∀ a, (h a).eval 1 = a) →
      h z = Polynomial.C z * Polynomial.X →
      P ∈ minimalPrimes A →
      ∃ x : A →ₐ[ℂ] ℂ, x z = 0 ∧ ∀ a ∈ P, x a = 0) := by
  classical
  intro A _ _ _ h z P h1 hz hP
  have hp : P.IsPrime := hP.1.1
  let f := (Polynomial.mapRingHom (Ideal.Quotient.mk P)).comp h.toRingHom
  have le : RingHom.ker f ≤ P := by
    intro a ha
    change (h a).map (Ideal.Quotient.mk P) = 0 at ha
    have he := congrArg (Polynomial.eval (Ideal.Quotient.mk P 1)) ha
    rw [Polynomial.eval_map_apply, h1, Polynomial.eval_zero] at he
    exact Ideal.Quotient.eq_zero_iff_mem.mp he
  have hle : P ≤ RingHom.ker f := hP.2 ⟨RingHom.ker_isPrime f, bot_le⟩ le
  obtain ⟨M,hM,hm⟩ := Ideal.ne_top_iff_exists_maximal.mp hp.ne_top
  let := Ideal.Quotient.field M
  have := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ M)
  let u : (A ⧸ M) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  let v : Polynomial A →ₐ[ℂ] A := (Polynomial.aeval (0 : A)).restrictScalars ℂ
  let x := (u.comp (Ideal.Quotient.mkₐ ℂ M)).comp (v.comp h)
  have he (a : A) (ha : (h a).eval 0 ∈ P) : x a = 0 := by
    change u (Ideal.Quotient.mk M ((h a).eval 0)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hm ha), map_zero]
  refine ⟨x, he z (by simp [hz]), fun a ha => he a ?_⟩
  have eq := hle ha
  change (h a).map (Ideal.Quotient.mk P) = 0 at eq
  have e := congrArg (Polynomial.eval (Ideal.Quotient.mk P 0)) eq
  rw [Polynomial.eval_map_apply, Polynomial.eval_zero] at e
  exact Ideal.Quotient.eq_zero_iff_mem.mp e
