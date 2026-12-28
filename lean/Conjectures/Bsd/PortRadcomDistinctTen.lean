import Mathlib

theorem Conjectures.Bsd.PortRadcomDistinctTen : (by
  classical
  exact
    (let IsLFunction : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun p : Nat.Primes =>
        (letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
         ((E.baseChange (Padic p)).localPolynomial (PadicInt p)).eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹) (L s)
    ∀ (a b : ℤ), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → ∀ (k : ℕ), 0 < k → (∃ (E : WeierstrassCurve ℚ), E.IsElliptic ∧ ∃ u : WeierstrassCurve.VariableChange ℚ, u • E = WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ) (Int.castRingHom ℚ) ∧ ∃ L : ℂ → ℂ, IsLFunction E L ∧ analyticOrderAt L 1 = (k : ℕ∞)) → ∃ P : Fin k → (WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ) (Int.castRingHom ℚ)).toAffine.Point, ∀ v : Fin k → ℤ, (∑ i, v i • P i) = 0 → v = 0) →
    (let IsLFunction : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun p : Nat.Primes =>
        (letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
         ((E.baseChange (Padic p)).localPolynomial (PadicInt p)).eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹) (L s)
    ∀ (a b : ℤ), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    (∃ (E : WeierstrassCurve ℚ), E.IsElliptic ∧ ∃ u : WeierstrassCurve.VariableChange ℚ, u • E = WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ) (Int.castRingHom ℚ) ∧ ∃ L : ℂ → ℂ, IsLFunction E L ∧ analyticOrderAt L 1 = ((10 : ℕ) : ℕ∞)) →
    ∃ P : Fin 10 → (WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ) (Int.castRingHom ℚ)).toAffine.Point,
      (∀ v : Fin 10 → ℤ, (∑ i, v i • P i) = 0 → v = 0) ∧ (∀ i : Fin 10, P i ≠ 0) ∧
      ∀ i j : Fin 10, i ≠ j → P i ≠ P j)) := by
  intro h
  refine fun a b hab hex => ?_
  obtain ⟨P, hP⟩ := h a b hab 10 (by norm_num) hex
  have key : ∀ i : Fin 10, (∑ t, (Pi.single i (1 : ℤ) : Fin 10 → ℤ) t • P t) = P i := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
    · intro t _ ht
      simp [Pi.single_apply, ht]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  refine ⟨P, hP, ?_, ?_⟩
  · intro i hi
    have hv := hP (Pi.single i (1 : ℤ) : Fin 10 → ℤ) (by rw [key i, hi])
    have h1 := congrFun hv i
    simp at h1
  · intro i j hij hEq
    have hsum : (∑ t, ((Pi.single i (1 : ℤ) : Fin 10 → ℤ) - (Pi.single j (1 : ℤ) : Fin 10 → ℤ)) t • P t) = 0 := by
      simp only [Pi.sub_apply, sub_smul]
      rw [Finset.sum_sub_distrib, key i, key j, hEq, sub_self]
    have hv := hP _ hsum
    have h1 := congrFun hv i
    simp [Ne.symm hij] at h1
