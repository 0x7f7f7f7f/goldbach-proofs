import Mathlib

theorem Conjectures.Bsd.PortShortTrackRankThree : (by
  classical
  exact
    (let IsLFunction : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun p : Nat.Primes =>
        (letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
         ((E.baseChange (Padic p)).localPolynomial (PadicInt p)).eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹) (L s)
    ∀ (a b : ℤ), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → ∀ (k : ℕ), 0 < k → (∃ (E : WeierstrassCurve ℚ), E.IsElliptic ∧ ∃ u : WeierstrassCurve.VariableChange ℚ, u • E = WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ) (Int.castRingHom ℚ) ∧ ∃ L : ℂ → ℂ, IsLFunction E L ∧ analyticOrderAt L 1 = (k : ℕ∞)) →
    let S := fun w : Fin k → ℤ => 10 * (8*k) * ∑ i, (w i).natAbs ^ 2
    ∃ (R : ℝ) (c : Fin k → ℚ), 0 < R ∧ (∀ i, 200 * (k:ℝ) * R ≤ (c i:ℝ)^2) ∧
    let Q := fun (w : Fin k → ℤ) (m : Fin k → ℕ) (z y : Fin k → ℝ) =>
      (∑ i, (m i:ℝ) * (z i - (c i:ℝ) * y i)^2) + 8 * (k:ℝ) * (∑ i, (w i:ℝ) * z i)^2
    let bound := fun (w : Fin k → ℤ) (m : Fin k → ℕ) (h : ℝ) =>
      ∀ u : Fin k → ℝ, (∀ z y : Fin k → ℝ, 4 * (k:ℝ) * (∑ i, u i * y i)^2 ≤ Q w m z y) →
        4 * (k:ℝ) * (∑ i, (u i)^2) ≤ h
    ∃ (P : Fin k → (WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ) (Int.castRingHom ℚ)).toAffine.Point) (C : ℝ) (B : ℕ),
      (∀ w : Fin k → ℤ, (∑ i, w i • P i) = 0 → B ≤ S w →
        ∃ m : Fin k → ℕ, (∀ i, S w ≤ m i) ∧ (∀ i, m i ≤ 2 * S w) ∧
          bound w m ((∑ i, R * (m i:ℝ)) + C))) →
    (let IsLFunction : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun p : Nat.Primes =>
        (letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
         ((E.baseChange (Padic p)).localPolynomial (PadicInt p)).eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹) (L s)
    ∀ (a b : ℤ), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    (∃ (E : WeierstrassCurve ℚ), E.IsElliptic ∧ ∃ u : WeierstrassCurve.VariableChange ℚ, u • E = WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ) (Int.castRingHom ℚ) ∧ ∃ L : ℂ → ℂ, IsLFunction E L ∧ analyticOrderAt L 1 = (3 : ℕ∞)) →
    let S := fun w : Fin 3 → ℤ => 10 * (8*3) * ∑ i, (w i).natAbs ^ 2
    ∃ (R : ℝ) (c : Fin 3 → ℚ), 0 < R ∧ (∀ i, 200 * (3:ℝ) * R ≤ (c i:ℝ)^2) ∧
    let Q := fun (w : Fin 3 → ℤ) (m : Fin 3 → ℕ) (z y : Fin 3 → ℝ) =>
      (∑ i, (m i:ℝ) * (z i - (c i:ℝ) * y i)^2) + 8 * (3:ℝ) * (∑ i, (w i:ℝ) * z i)^2
    let bound := fun (w : Fin 3 → ℤ) (m : Fin 3 → ℕ) (h : ℝ) =>
      ∀ u : Fin 3 → ℝ, (∀ z y : Fin 3 → ℝ, 4 * (3:ℝ) * (∑ i, u i * y i)^2 ≤ Q w m z y) →
        4 * (3:ℝ) * (∑ i, (u i)^2) ≤ h
    ∃ (P : Fin 3 → (WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ) (Int.castRingHom ℚ)).toAffine.Point) (C : ℝ) (B : ℕ),
      (∀ w : Fin 3 → ℤ, (∑ i, w i • P i) = 0 → B ≤ S w →
        ∃ m : Fin 3 → ℕ, (∀ i, S w ≤ m i) ∧ (∀ i, m i ≤ 2 * S w) ∧
          bound w m ((∑ i, R * (m i:ℝ)) + C)))) := by
  intro h IsLFunction a b hab hex
  exact h a b hab 3 (by norm_num) hex
