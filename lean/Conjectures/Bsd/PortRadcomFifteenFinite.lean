import Mathlib

theorem Conjectures.Bsd.PortRadcomFifteenFinite : (by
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
          ∃ L : ℂ → ℂ, IsLFunction E L ∧ analyticOrderAt L 1 = ((15 : ℕ) : ℕ∞)) →
      ∃ P : Fin 15 →
          (WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ) (Int.castRingHom ℚ)).toAffine.Point,
        (∀ v : Fin 15 → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0) ∧
        (∀ i : Fin 15, P i ≠ 0) ∧
        (∀ (i : Fin 15) (n : ℤ), n • P i = 0 → n = 0) ∧
        (∀ v : Fin 15 → ℤ, (∑ i, v i • P i) = 0 → v = 0))) := by
  classical
  intro _isL h a b hdisc hex
  obtain ⟨P, hP⟩ := h a b hdisc 15 (by norm_num) hex
  have hsum : ∀ (i : Fin 15) (n : ℤ),
      (∑ k, (Pi.single i n : Fin 15 → ℤ) k • P k) = n • P i := by
    intro i n
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb]
      simp
    · intro hi
      simp at hi
  refine ⟨P, ?_, ?_, ?_, hP⟩
  · intro v hv
    obtain ⟨n, hn, hnv⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hv
    have hmul : (∑ i, ((n : ℤ) * v i) • P i) = 0 := by
      have h2 : ((n : ℤ)) • (∑ i, v i • P i) = 0 := by
        simpa using hnv
      rw [Finset.smul_sum] at h2
      simpa [smul_smul] using h2
    have hv0 := hP (fun i => (n : ℤ) * v i) hmul
    funext i
    have hi := congrFun hv0 i
    simp only [Pi.zero_apply] at hi ⊢
    rcases mul_eq_zero.mp hi with h0 | h0
    · exact absurd h0 (by exact_mod_cast hn.ne')
    · exact h0
  · intro i hi
    have h1 := hP (Pi.single i (1 : ℤ) : Fin 15 → ℤ) (by rw [hsum i 1, hi]; simp)
    have h2 := congrFun h1 i
    rw [Pi.single_eq_same] at h2
    simp at h2
  · intro i n hn
    have h1 := hP (Pi.single i n : Fin 15 → ℤ) (by rw [hsum i n]; exact hn)
    have h2 := congrFun h1 i
    rw [Pi.single_eq_same] at h2
    simpa using h2
