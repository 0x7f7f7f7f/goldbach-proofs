import Mathlib

private theorem torsionCoefficients {ι A : Type} [Fintype ι] [AddCommGroup A]
    (P : ι → A) (h : ∀ v : ι → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0) :
    (∀ v : ι → ℤ, (∑ i, v i • P i) = 0 → ∀ i, v i = 0) ∧
    (∀ i, P i ≠ 0) ∧
    (∀ i (n : ℤ), IsOfFinAddOrder (n • P i) → n = 0) ∧
    (∀ v : ι → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0) := by
  classical
  have independent : LinearIndependent ℤ P := by
    refine Fintype.linearIndependent_iff.mpr fun v hv i => congrFun (h v ?_) i
    rw [hv]
    exact IsOfFinAddOrder.zero
  refine ⟨Fintype.linearIndependent_iff.mp independent, independent.ne_zero, ?_, h⟩
  intro i n hn
  have heq := h (fun j => if j = i then n else 0) (by simpa [ite_smul] using hn)
  simpa using congrFun heq i

theorem Conjectures.Bsd.PortIndependentSixtysixCoefficient : (by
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
      ((66 : ℕ) : ℕ∞) ≤ analyticOrderAt L 1 →
        ∃ P : Fin 66 → E.Point,
          (∀ v : Fin 66 → ℤ, (∑ i, v i • P i) = 0 → ∀ i : Fin 66, v i = 0) ∧
          (∀ i : Fin 66, P i ≠ 0) ∧
          (∀ (i : Fin 66) (n : ℤ), IsOfFinAddOrder (n • P i) → n = 0) ∧
          (∀ v : Fin 66 → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0))) := by
  intro localFactor IsL lower E inst L hL horder
  obtain ⟨P, hP⟩ := lower E L hL 66 horder
  exact ⟨P, torsionCoefficients P hP⟩
