import Mathlib

theorem Conjectures.Bsd.PortIndependentSeventeenCoefficient : (by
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
    let pointRank : WeierstrassCurve.Affine ℚ → Cardinal.{0} :=
      fun E => Module.rank ℤ E.Point;
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      ∀ m : ℕ, (m : ℕ∞) ≤ analyticOrderAt L 1 →
        ∃ P : Fin m → E.Point,
          ∀ v : Fin m → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0) →
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      ((17 : ℕ) : ℕ∞) ≤ analyticOrderAt L 1 →
        ∃ P : Fin 17 → E.Point,
          (∀ i : Fin 17, P i ≠ 0) ∧
          (∀ (i : Fin 17) (n : ℤ), IsOfFinAddOrder (n • P i) → n = 0) ∧
          (∀ v : Fin 17 → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0) ∧
          (∀ v : Fin 17 → ℤ, (∑ i, v i • P i) = 0 → ∀ i : Fin 17, v i = 0))) := by
  intro localFactor IsLFunction pointRank h E inst L hL h17
  obtain ⟨P, hP⟩ := h E L hL 17 h17
  have hsingle : ∀ (i : Fin 17) (n : ℤ), (∑ k, (Pi.single i n : Fin 17 → ℤ) k • P k) = n • P i := by
    intro i n
    simp [Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ]
  have hcoeff : ∀ (i : Fin 17) (n : ℤ), IsOfFinAddOrder (n • P i) → n = 0 := by
    intro i n hn
    have hv := hP (Pi.single i n : Fin 17 → ℤ) (by rwa [hsingle i n])
    have hi := congrFun hv i
    simpa using hi
  have hne : ∀ i : Fin 17, P i ≠ 0 := by
    intro i hi
    have h1 := hcoeff i 1 (by rw [hi]; exact ⟨1, by norm_num, by simp [Function.IsPeriodicPt, Function.IsFixedPt]⟩)
    norm_num at h1
  have hpoint : ∀ v : Fin 17 → ℤ, (∑ i, v i • P i) = 0 →
      ∀ i : Fin 17, v i = 0 := by
    intro v hv i
    have hv0 := hP v (by rw [hv]; exact ⟨1, by norm_num, by simp [Function.IsPeriodicPt, Function.IsFixedPt]⟩)
    rw [hv0]
    rfl
  exact ⟨P, hne, hcoeff, hP, hpoint⟩
