import Mathlib

theorem Conjectures.Bsd.PortRadcomOnehundredeightysevenCoefficient : (by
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
          ∃ L : ℂ → ℂ, IsL E L ∧ analyticOrderAt L 1 = ((187 : ℕ) : ℕ∞)) →
      ∃ P : Fin 187 → (WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ)
          (Int.castRingHom ℚ)).toAffine.Point,
        (∀ i : Fin 187, P i ≠ 0) ∧
        (∀ (i : Fin 187) (n : ℤ), n • P i = 0 → n = 0) ∧
        (∀ v : Fin 187 → ℤ, (∑ i, v i • P i) = 0 → ∀ i : Fin 187, v i = 0) ∧
        Function.Injective (fun v : Fin 187 → ℤ => ∑ i, v i • P i))) := by
  dsimp only
  intro H a b h e
  obtain ⟨P,inj⟩:=H a b h 187 (by decide) e
  have single : ∀ (i : Fin 187) (n : ℤ), n • P i = 0 → n = 0 := by
    intro i n hn
    have k:=inj (fun j=>if i=j then n else 0) (by simpa [ite_smul] using hn)
    simpa using congrFun k i
  refine ⟨P,?_,single,?_,?_⟩
  · intro i hi
    exact one_ne_zero (single i 1 (by simp [hi]))
  · intro v hv i
    exact congrFun (inj v hv) i
  · intro v w hv
    exact sub_eq_zero.mp (inj (v-w) (by simp only [Pi.sub_apply,sub_smul,Finset.sum_sub_distrib];exact sub_eq_zero.mpr hv))
