import Mathlib

theorem Conjectures.Bsd.PortRadcomTwohundredseventyeightCoefficient : (by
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
          ∃ L : ℂ → ℂ, IsL E L ∧ analyticOrderAt L 1 = ((278 : ℕ) : ℕ∞)) →
      ∃ P : Fin 278 → (WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ)
          (Int.castRingHom ℚ)).toAffine.Point,
        (∀ i : Fin 278, P i ≠ 0) ∧
        (∀ (i : Fin 278) (n : ℤ), n • P i = 0 → n = 0) ∧
        (∀ v : Fin 278 → ℤ, (∑ i, v i • P i) = 0 → ∀ i : Fin 278, v i = 0) ∧
        Function.Injective (fun v : Fin 278 → ℤ => ∑ i, v i • P i))) := by
  classical
  intro lf il eu h a b hab he
  obtain ⟨P,hP⟩ := h a b hab 278 (by decide) he
  have key (i : Fin 278) (n : ℤ) (hz : n • P i = 0) : n = 0 := by
    have hv := hP (Pi.single i n) (by
      rw [Finset.sum_eq_single i]
      · simpa using hz
      · intro j _ hj
        simp [Pi.single_apply,hj]
      · simp)
    simpa using congrFun hv i
  refine ⟨P,fun i hi => one_ne_zero (key i 1 (by simp [hi])),key,fun v hv i => congrFun (hP v hv) i,?_⟩
  intro v w hv
  apply sub_eq_zero.mp
  apply hP
  simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr hv
