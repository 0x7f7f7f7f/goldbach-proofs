import Mathlib

theorem Conjectures.Bsd.PortIndependentFortytwoCoefficient : (by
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
      ((42 : ℕ) : ℕ∞) ≤ analyticOrderAt L 1 →
        ∃ P : Fin 42 → E.Point,
          (∀ v : Fin 42 → ℤ, (∑ i, v i • P i) = 0 → ∀ i : Fin 42, v i = 0) ∧
          (∀ i : Fin 42, P i ≠ 0) ∧
          (∀ (i : Fin 42) (n : ℤ), IsOfFinAddOrder (n • P i) → n = 0) ∧
          (∀ v : Fin 42 → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0))) := by
  intro localFactor IsLFunction h E hE L hL hr
  obtain ⟨P,hP⟩ := h E L hL 42 hr
  have hs (i : Fin 42) (n : ℤ) (hn : IsOfFinAddOrder (n • P i)) : n = 0 := by
    have hz := hP (fun j => if i = j then n else 0) (by simpa [ite_smul] using hn)
    simpa using congrFun hz i
  refine ⟨P,fun v hv i => congrFun (hP v (by simp [hv])) i,?_,hs,hP⟩
  exact fun i hi => one_ne_zero (hs i 1 (by simp [hi]))
