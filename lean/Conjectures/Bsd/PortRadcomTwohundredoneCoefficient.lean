import Mathlib

theorem Conjectures.Bsd.PortRadcomTwohundredoneCoefficient : (by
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
          ∃ L : ℂ → ℂ, IsL E L ∧ analyticOrderAt L 1 = ((201 : ℕ) : ℕ∞)) →
      ∃ P : Fin 201 → (WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ)
          (Int.castRingHom ℚ)).toAffine.Point,
        (∀ i : Fin 201, P i ≠ 0) ∧
        (∀ (i : Fin 201) (n : ℤ), n • P i = 0 → n = 0) ∧
        (∀ v : Fin 201 → ℤ, (∑ i, v i • P i) = 0 → ∀ i : Fin 201, v i = 0) ∧
        Function.Injective (fun v : Fin 201 → ℤ => ∑ i, v i • P i))) := by
  intro lf IsL _Euler h a b hab hex
  obtain ⟨P,hP⟩ := h a b hab 201 (by norm_num) hex
  have noTor : ∀ i (n : ℤ), n • P i = 0 → n = 0 := by
    intro i n hn
    let u : Fin 201 → ℤ := fun j => if j = i then n else 0
    have hu := hP u (by simpa [u,ite_smul] using hn)
    simpa [u] using congrFun hu i
  refine ⟨P,fun i hi => one_ne_zero (noTor i 1 (by simp [hi])),noTor,fun v hv i => congrFun (hP v hv) i,?_⟩
  intro v w hv
  exact sub_eq_zero.mp (hP (v-w) (by simpa only [Pi.sub_apply,sub_smul,Finset.sum_sub_distrib] using sub_eq_zero.mpr hv))
