import Mathlib

theorem Conjectures.Bsd.PortIndependentThirteenDistinct : (by
  classical
  exact
    (let localFactor : (E : WeierstrassCurve.Affine ℚ) → ℂ → Nat.Primes → ℂ :=
      fun E s p =>
        letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
        let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
        (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let IsLFunction : (E : WeierstrassCurve.Affine ℚ) → (ℂ → ℂ) → Prop :=
      fun E L => Differentiable ℂ L ∧
        ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)
    let pointRank : WeierstrassCurve.Affine ℚ → Cardinal.{0} :=
      fun E => Module.rank ℤ E.Point
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      ∀ m : ℕ, (m : ℕ∞) ≤ analyticOrderAt L 1 →
        ∃ P : Fin m → E.Point,
          ∀ v : Fin m → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0) →
    (let localFactor : (E : WeierstrassCurve.Affine ℚ) → ℂ → Nat.Primes → ℂ :=
      fun E s p =>
        letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
        let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
        (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let IsLFunction : (E : WeierstrassCurve.Affine ℚ) → (ℂ → ℂ) → Prop :=
      fun E L => Differentiable ℂ L ∧
        ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)
    let pointRank : WeierstrassCurve.Affine ℚ → Cardinal.{0} :=
      fun E => Module.rank ℤ E.Point
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      ((13 : ℕ) : ℕ∞) ≤ analyticOrderAt L 1 →
        ∃ P : Fin 13 → E.Point,
          (∀ v : Fin 13 → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0) ∧
          (∀ i : Fin 13, P i ≠ 0) ∧ ∀ i j : Fin 13, i ≠ j → P i ≠ P j)) := by
  intro h
  refine fun E _ L hL hm => ?_
  obtain ⟨P, hP⟩ := h E L hL 13 hm
  have key : ∀ i : Fin 13, (∑ t, (Pi.single i (1 : ℤ) : Fin 13 → ℤ) t • P t) = P i := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
    · intro t _ ht
      simp [Pi.single_apply, ht]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  refine ⟨P, hP, ?_, ?_⟩
  · intro i hi
    have hv := hP (Pi.single i (1 : ℤ) : Fin 13 → ℤ) (by rw [key i, hi]; exact ⟨1, by norm_num, rfl⟩)
    have h1 := congrFun hv i
    simp at h1
  · intro i j hij hEq
    have hsum : (∑ t, ((Pi.single i (1 : ℤ) : Fin 13 → ℤ) - (Pi.single j (1 : ℤ) : Fin 13 → ℤ)) t • P t) = 0 := by
      simp only [Pi.sub_apply, sub_smul]
      rw [Finset.sum_sub_distrib, key i, key j, hEq, sub_self]
    have hv := hP _ (by rw [hsum]; exact ⟨1, by norm_num, rfl⟩)
    have h1 := congrFun hv i
    simp [Ne.symm hij] at h1
