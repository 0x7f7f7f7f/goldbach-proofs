import Mathlib

theorem Conjectures.Bsd.PortRadcomDistinctPoint : (by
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
    (∃ (E : WeierstrassCurve ℚ), E.IsElliptic ∧ ∃ u : WeierstrassCurve.VariableChange ℚ, u • E = WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ) (Int.castRingHom ℚ) ∧ ∃ L : ℂ → ℂ, IsLFunction E L ∧ analyticOrderAt L 1 = (4 : ℕ∞)) → ∃ P : Fin 4 → (WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ) (Int.castRingHom ℚ)).toAffine.Point,
      (∀ i j : Fin 4, i ≠ j → P i ≠ P j) ∧
      ∀ v : Fin 4 → ℤ, (∑ i, v i • P i) = 0 → v = 0)) := by
  intro h IsLFunction a b hab hex
  obtain ⟨P, hP⟩ := h a b hab 4 (by norm_num) hex
  refine ⟨P, ?_, hP⟩
  intro i j hij heq
  have h1 : (∑ t : Fin 4, (Pi.single i (1 : ℤ) : Fin 4 → ℤ) t • P t) = P i := by
    simp [Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ]
  have h2 : (∑ t : Fin 4, (Pi.single j (1 : ℤ) : Fin 4 → ℤ) t • P t) = P j := by
    simp [Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ]
  have hsum : (∑ t : Fin 4, ((Pi.single i (1 : ℤ) : Fin 4 → ℤ) t -
      (Pi.single j (1 : ℤ) : Fin 4 → ℤ) t) • P t) = P i - P j := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [h1, h2]
  have hv := hP (fun t => (Pi.single i (1 : ℤ) : Fin 4 → ℤ) t -
    (Pi.single j (1 : ℤ) : Fin 4 → ℤ) t) (by rw [hsum, heq, sub_self])
  have hi := congrFun hv i
  simp [Pi.single_apply, hij] at hi
