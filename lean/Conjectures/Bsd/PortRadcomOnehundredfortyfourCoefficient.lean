import Mathlib

theorem Conjectures.Bsd.PortRadcomOnehundredfortyfourCoefficient : (by
  classical
  exact
    let lf : WeierstrassCurve ℚ → ℂ → Nat.Primes → ℂ := fun E s p =>
      letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
      let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
      (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let IsL : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
    let Euler : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
    (∀ (a b : ℤ), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → ∀ (k : ℕ), 0 < k →
      (∃ (E : WeierstrassCurve ℚ), E.IsElliptic ∧
        ∃ u : WeierstrassCurve.VariableChange ℚ,
          u • E = WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ)
            (Int.castRingHom ℚ) ∧
          ∃ L : ℂ → ℂ, IsL E L ∧ analyticOrderAt L 1 = (k : ℕ∞)) →
      ∃ P : Fin k → (WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ)
          (Int.castRingHom ℚ)).toAffine.Point,
        ∀ v : Fin k → ℤ, (∑ i, v i • P i) = 0 → v = 0) →
    (∀ (a b : ℤ), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      (∃ (E : WeierstrassCurve ℚ), E.IsElliptic ∧
        ∃ u : WeierstrassCurve.VariableChange ℚ,
          u • E = WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ)
            (Int.castRingHom ℚ) ∧
          ∃ L : ℂ → ℂ, IsL E L ∧ analyticOrderAt L 1 = ((144 : ℕ) : ℕ∞)) →
      ∃ P : Fin 144 → (WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ)
          (Int.castRingHom ℚ)).toAffine.Point,
        (∀ i : Fin 144, P i ≠ 0) ∧
        (∀ (i : Fin 144) (n : ℤ), n • P i = 0 → n = 0) ∧
        (∀ v : Fin 144 → ℤ, (∑ i, v i • P i) = 0 → ∀ i : Fin 144, v i = 0) ∧
        Function.Injective (fun v : Fin 144 → ℤ => ∑ i, v i • P i))) := by
  intro _ _ _ h a b u t
  obtain ⟨P,p⟩ := h a b u 144 (by decide) (by simpa using t)
  have m (i : Fin 144) (n : ℤ) (e : n • P i = 0) : n = 0 := by
    have g := p (fun j => if j = i then n else 0) (by simp [ite_smul,e])
    simpa using congrFun g i
  have nz (i) (e : P i = 0) := one_ne_zero (m i 1 (by simp [e]))

  have q (v : Fin 144 → ℤ) (e : (∑ i, v i • P i) = 0) : v = 0 := p v e
  have inj : Function.Injective (fun v : Fin 144 → ℤ => ∑ i, v i • P i) := by
    intro v w e
    apply sub_eq_zero.mp
    apply q
    simp only [Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr e
  refine ⟨P,?_⟩
  repeat' apply And.intro
  all_goals first | exact p | exact q | exact nz | exact m | exact inj | exact fun v e i => congrFun (q v e) i | exact fun v e i => congrFun (p v e) i
