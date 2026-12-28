import Mathlib

theorem Conjectures.Bsd.PortRadcomFortyfiveCoefficient : (by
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
          ∃ L : ℂ → ℂ, IsL E L ∧ analyticOrderAt L 1 = ((45 : ℕ) : ℕ∞)) →
      ∃ P : Fin 45 → (WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ)
          (Int.castRingHom ℚ)).toAffine.Point,
        (∀ i : Fin 45, P i ≠ 0) ∧
        (∀ (i : Fin 45) (n : ℤ), n • P i = 0 → n = 0) ∧
        (∀ v : Fin 45 → ℤ, (∑ i, v i • P i) = 0 → ∀ i : Fin 45, v i = 0) ∧
        Function.Injective (fun v : Fin 45 → ℤ => ∑ i, v i • P i))) := by
  intro lf IsL Euler h a b hd ho
  obtain ⟨P, hp⟩ := h a b hd _ (by decide) ho
  have unit (i) (n : ℤ) (hn : n • P i = 0) : n = 0 := by
    let v := fun j => if j = i then n else (0:ℤ)
    have e := hp v (by simpa [v, ite_smul] using hn)
    simpa [v] using congrFun e i
  refine ⟨P, ?_, unit, fun v hv i => congrFun (hp v hv) i, ?_⟩
  · intro i hi
    exact one_ne_zero (unit i 1 (by rwa [one_smul]))
  · intro v w he
    apply sub_eq_zero.mp
    apply hp
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr he
