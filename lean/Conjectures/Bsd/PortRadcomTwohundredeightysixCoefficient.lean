import Mathlib

theorem Conjectures.Bsd.PortRadcomTwohundredeightysixCoefficient : (by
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
          ∃ L : ℂ → ℂ, IsL E L ∧ analyticOrderAt L 1 = ((286 : ℕ) : ℕ∞)) →
      ∃ P : Fin 286 → (WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ)
          (Int.castRingHom ℚ)).toAffine.Point,
        (∀ i : Fin 286, P i ≠ 0) ∧
        (∀ (i : Fin 286) (n : ℤ), n • P i = 0 → n = 0) ∧
        (∀ v : Fin 286 → ℤ, (∑ i, v i • P i) = 0 → ∀ i : Fin 286, v i = 0) ∧
        Function.Injective (fun v : Fin 286 → ℤ => ∑ i, v i • P i))) := by
  intro lf IsL _Euler h a b hn horder
  obtain ⟨P, hp⟩ := h a b hn 286 (by norm_num) horder
  have solo (i : Fin 286) (n : ℤ) (h0 : n • P i = 0) : n = 0 := by
    have u := hp (fun j => if j = i then n else 0) (by
      simpa only [ite_smul, zero_zsmul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h0)
    simpa using congrFun u i
  refine ⟨P, ?_, solo, fun v hz => fun i => congrFun (hp v hz) i, ?_⟩
  · intro i hi
    exact one_ne_zero (solo i 1 (by rw [hi, zsmul_zero]))
  · intro u v he
    have hu := hp (u-v) (by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr he)
    exact sub_eq_zero.mp hu
