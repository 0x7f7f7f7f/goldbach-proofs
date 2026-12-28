import Mathlib

theorem Conjectures.Bsd.PortRadcomFourteenPointwise : (by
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
    (∃ (E : WeierstrassCurve ℚ), E.IsElliptic ∧ ∃ u : WeierstrassCurve.VariableChange ℚ, u • E = WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ) (Int.castRingHom ℚ) ∧ ∃ L : ℂ → ℂ, IsLFunction E L ∧ analyticOrderAt L 1 = ((14 : ℕ) : ℕ∞)) →
    ∃ P : Fin 14 → (WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ) (Int.castRingHom ℚ)).toAffine.Point,
      (∀ v : Fin 14 → ℤ, (∑ i, v i • P i) = 0 → v = 0) ∧
      (∀ v : Fin 14 → ℤ, (∑ i, v i • P i) = 0 → ∀ i : Fin 14, v i = 0) ∧
      ∀ i : Fin 14, ∀ n : ℤ, n ≠ 0 → n • P i ≠ 0)) := by
  intro h
  dsimp only
  intro a b hab hex
  obtain ⟨P, hP⟩ := h a b hab 14 (by norm_num) hex
  refine ⟨P, hP, ?_, ?_⟩
  · intro v hv i
    have hv0 := hP v hv
    rw [hv0]
    rfl
  · intro i n hn hzero
    have hsum : (∑ j, (Pi.single i n : Fin 14 → ℤ) j • P j) = 0 := by
      rw [Fintype.sum_single_smul]
      exact hzero
    have hv0 := hP (Pi.single i n : Fin 14 → ℤ) hsum
    have h2 := congrFun hv0 i
    simp at h2
    exact hn h2
