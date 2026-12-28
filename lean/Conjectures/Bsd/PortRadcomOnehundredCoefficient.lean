import Mathlib

theorem Conjectures.Bsd.PortRadcomOnehundredCoefficient : (by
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
          ∃ L : ℂ → ℂ, IsL E L ∧ analyticOrderAt L 1 = ((100 : ℕ) : ℕ∞)) →
      ∃ P : Fin 100 → (WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ)
          (Int.castRingHom ℚ)).toAffine.Point,
        (∀ i : Fin 100, P i ≠ 0) ∧
        (∀ (i : Fin 100) (n : ℤ), n • P i = 0 → n = 0) ∧
        (∀ v : Fin 100 → ℤ, (∑ i, v i • P i) = 0 → ∀ i : Fin 100, v i = 0) ∧
        Function.Injective (fun v : Fin 100 → ℤ => ∑ i, v i • P i))) := by
  
  dsimp only
  intro h a b hab hE
  obtain ⟨P, hP⟩ := h a b hab 100 (by norm_num) hE
  refine ⟨P, ?_, ?_, fun v hv i => congrFun (hP v hv) i, ?_⟩
  · intro i hi
    let v : Fin 100 → ℤ := fun j => if j = i then 1 else 0
    have hsum : (∑ j, v j • P j) = 0 := by
      rw [Finset.sum_eq_single i]
      · simp [v, hi]
      · intro j _ hji; simp [v, hji]
      · intro hij; exact absurd (Finset.mem_univ i) hij
    have hv := congrFun (hP v hsum) i
    simp [v] at hv
  · intro i n hn
    let v : Fin 100 → ℤ := fun j => if j = i then n else 0
    have hsum : (∑ j, v j • P j) = 0 := by
      rw [Finset.sum_eq_single i]
      · simp [v, hn]
      · intro j _ hji; simp [v, hji]
      · intro hij; exact absurd (Finset.mem_univ i) hij
    have hv := congrFun (hP v hsum) i
    simpa [v] using hv
  · intro v w hvw
    have hsub : (∑ i, (v i - w i) • P i) = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hvw, sub_self]
    have hzero := hP (fun i => v i - w i) hsub
    funext i
    have := congrFun hzero i
    exact sub_eq_zero.mp this
