import Mathlib

theorem Conjectures.Bsd.PortIndependentEightythreeCoefficient : (by
  classical
  exact
    let localFactor : (E : WeierstrassCurve.Affine ℚ) → ℂ → Nat.Primes → ℂ :=
      fun E s p =>
        letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
        let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
        (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let IsLFunction : (E : WeierstrassCurve.Affine ℚ) → (ℂ → ℂ) → Prop :=
      fun E L => Differentiable ℂ L ∧
        ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      ∀ m : ℕ, (m : ℕ∞) ≤ analyticOrderAt L 1 →
        ∃ P : Fin m → E.Point,
          ∀ v : Fin m → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0) →
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      ((83 : ℕ) : ℕ∞) ≤ analyticOrderAt L 1 →
        ∃ P : Fin 83 → E.Point,
          (∀ v : Fin 83 → ℤ, (∑ i, v i • P i) = 0 → ∀ i : Fin 83, v i = 0) ∧
          (∀ i : Fin 83, P i ≠ 0) ∧
          (∀ (i : Fin 83) (n : ℤ), IsOfFinAddOrder (n • P i) → n = 0) ∧
          (∀ v : Fin 83 → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0))) := by
  intro _ _ h E _ L a b
  obtain ⟨P,p⟩ := h E L a 83 b
  have m (i : Fin 83) (n : ℤ) (e : IsOfFinAddOrder (n • P i)) : n = 0 := by
    have g := p (fun j => if j = i then n else 0) (by simpa [ite_smul] using e)
    simpa using congrFun g i
  have nz (i) (e : P i = 0) := one_ne_zero (m i 1 (by simp [e]))

  have q (v : Fin 83 → ℤ) (e : (∑ i, v i • P i) = 0) : v = 0 := p v (by rw [e];simp)
  have inj : Function.Injective (fun v : Fin 83 → ℤ => ∑ i, v i • P i) := by
    intro v w e
    apply sub_eq_zero.mp
    apply q
    simp only [Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr e
  refine ⟨P,?_⟩
  repeat' apply And.intro
  all_goals first | exact p | exact q | exact nz | exact m | exact inj | exact fun v e i => congrFun (q v e) i | exact fun v e i => congrFun (p v e) i
