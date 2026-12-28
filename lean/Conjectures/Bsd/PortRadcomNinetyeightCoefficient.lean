import Mathlib

theorem Conjectures.Bsd.PortRadcomNinetyeightCoefficient : (by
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
          ∃ L : ℂ → ℂ, IsL E L ∧ analyticOrderAt L 1 = ((98 : ℕ) : ℕ∞)) →
      ∃ P : Fin 98 → (WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ)
          (Int.castRingHom ℚ)).toAffine.Point,
        (∀ i : Fin 98, P i ≠ 0) ∧
        (∀ (i : Fin 98) (n : ℤ), n • P i = 0 → n = 0) ∧
        (∀ v : Fin 98 → ℤ, (∑ i, v i • P i) = 0 → ∀ i : Fin 98, v i = 0) ∧
        Function.Injective (fun v : Fin 98 → ℤ => ∑ i, v i • P i))) := by
  intro lf IsL _Euler choosePoints a b good h
  obtain ⟨points, free⟩ := choosePoints a b good 98 (by decide) h
  have independent : Function.Injective (fun v : Fin 98 → ℤ => ∑ i, v i • points i) := by
    intro x y eq
    apply sub_eq_zero.mp
    apply free
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr eq
  have solo (i : Fin 98) (z : ℤ) (hz : z • points i = 0) : z = 0 := by
    have h0 := free (Pi.single i z) (by
      rw [Finset.sum_eq_single i]
      · simpa using hz
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · simp)
    simpa using congrFun h0 i
  exact ⟨points, fun i hi => one_ne_zero (solo i 1 (by simp [hi])), solo,
    fun v hv i => congrFun (free v hv) i, independent⟩
