import Mathlib

private theorem independentCoefficients {ι A : Type} [Fintype ι] [AddCommGroup A]
    (P : ι → A) (h : ∀ v : ι → ℤ, (∑ i, v i • P i) = 0 → v = 0) :
    (∀ i, P i ≠ 0) ∧
    (∀ i (n : ℤ), n • P i = 0 → n = 0) ∧
    (∀ v : ι → ℤ, (∑ i, v i • P i) = 0 → ∀ i, v i = 0) ∧
    Function.Injective (fun v : ι → ℤ => ∑ i, v i • P i) := by
  have independent : LinearIndependent ℤ P :=
    Fintype.linearIndependent_iff.mpr fun v hv i => congrFun (h v hv) i
  refine ⟨independent.ne_zero, ?_, Fintype.linearIndependent_iff.mp independent, ?_⟩
  · intro i n hn
    exact independent.smul_left_injective i (hn.trans (zero_smul ℤ (P i)).symm)
  · intro v w heq
    exact funext (Fintype.linearIndependent_iffₛ.mp independent v w heq)

theorem Conjectures.Bsd.PortRadcomOnehundredtwentyfourCoefficient : (by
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
          ∃ L : ℂ → ℂ, IsL E L ∧ analyticOrderAt L 1 = ((124 : ℕ) : ℕ∞)) →
      ∃ P : Fin 124 → (WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ)
          (Int.castRingHom ℚ)).toAffine.Point,
        (∀ i : Fin 124, P i ≠ 0) ∧
        (∀ (i : Fin 124) (n : ℤ), n • P i = 0 → n = 0) ∧
        (∀ v : Fin 124 → ℤ, (∑ i, v i • P i) = 0 → ∀ i : Fin 124, v i = 0) ∧
        Function.Injective (fun v : Fin 124 → ℤ => ∑ i, v i • P i))) := by
  intro lf IsL _Euler lower a b hdisc hL
  obtain ⟨P, hP⟩ := lower a b hdisc 124 (by decide) hL
  exact ⟨P, independentCoefficients P hP⟩
