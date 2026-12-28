import Mathlib

theorem Conjectures.Bsd.PortRadcomSeventeenCoefficient : (by
  classical
  exact
  let IsLFunction : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun p : Nat.Primes =>
        (letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
         ((E.baseChange (Padic p)).localPolynomial (PadicInt p)).eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹) (L s);
    (∀ (a b : ℤ), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → ∀ (k : ℕ), 0 < k → (∃ (E : WeierstrassCurve ℚ), E.IsElliptic ∧ ∃ u : WeierstrassCurve.VariableChange ℚ, u • E = WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ) (Int.castRingHom ℚ) ∧ ∃ L : ℂ → ℂ, IsLFunction E L ∧ analyticOrderAt L 1 = (k : ℕ∞)) → ∃ P : Fin k → (WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ) (Int.castRingHom ℚ)).toAffine.Point, ∀ v : Fin k → ℤ, (∑ i, v i • P i) = 0 → v = 0) →
    (∀ (a b : ℤ), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      (∃ (E : WeierstrassCurve ℚ), E.IsElliptic ∧
        ∃ u : WeierstrassCurve.VariableChange ℚ,
          u • E = WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ) (Int.castRingHom ℚ) ∧
          ∃ L : ℂ → ℂ, IsLFunction E L ∧ analyticOrderAt L 1 = ((17 : ℕ) : ℕ∞)) →
      ∃ P : Fin 17 → (WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ) (Int.castRingHom ℚ)).toAffine.Point,
        (∀ i : Fin 17, P i ≠ 0) ∧
        (∀ (i : Fin 17) (n : ℤ), n • P i = 0 → n = 0) ∧
        (∀ v : Fin 17 → ℤ, (∑ i, v i • P i) = 0 → v = 0) ∧
        (∀ v : Fin 17 → ℤ, (∑ i, v i • P i) = 0 → ∀ i : Fin 17, v i = 0))) := by
  intro IsLFunction h a b hdisc hex
  obtain ⟨P, hP⟩ := h a b hdisc 17 (by norm_num) hex
  have hsingle : ∀ (i : Fin 17) (n : ℤ), (∑ k, (Pi.single i n : Fin 17 → ℤ) k • P k) = n • P i := by
    intro i n
    simp [Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ]
  have hcoeff : ∀ (i : Fin 17) (n : ℤ), n • P i = 0 → n = 0 := by
    intro i n hn
    have hv := hP (Pi.single i n : Fin 17 → ℤ) (by rwa [hsingle i n])
    have hi := congrFun hv i
    simpa using hi
  have hne : ∀ i : Fin 17, P i ≠ 0 := by
    intro i hi
    have h1 := hcoeff i 1 (by simp [hi])
    norm_num at h1
  have hpoint : ∀ v : Fin 17 → ℤ, (∑ i, v i • P i) = 0 →
      ∀ i : Fin 17, v i = 0 := by
    intro v hv i
    have hv0 := hP v hv
    rw [hv0]
    rfl
  exact ⟨P, hne, hcoeff, hP, hpoint⟩
