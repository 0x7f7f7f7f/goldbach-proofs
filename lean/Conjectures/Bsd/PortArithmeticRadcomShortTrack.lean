import Mathlib

theorem Conjectures.Bsd.PortArithmeticRadcomShortTrack : (by
  classical
  exact
    (let lf : WeierstrassCurve ℚ → ℂ → Nat.Primes → ℂ := fun E s p =>
  letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
  (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
let IsL : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
  Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
let Euler : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
  ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
let IsC : WeierstrassCurve ℚ → (ℂ → ℂ) → (ℂ → ℂ) → Prop := fun E L Λ =>
  IsL E L ∧ Differentiable ℂ Λ ∧
  (∃ N : ℕ, 0 < N ∧ ∀ s : ℂ, 0 < s.re →
    Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s) ∧
  (∃ w : ℂ, (w = 1 ∨ w = -1) ∧ ∀ s : ℂ, Λ (2 - s) = w * Λ s)
let RankBound : WeierstrassCurve ℚ → Prop := fun E =>
  ∀ L : ℂ → ℂ, IsL E L → ∃ a : ℕ, analyticOrderAt L 1 = a ∧ (Module.rank ℤ E.toAffine.Point) ≤ a
let EllipticRH : WeierstrassCurve ℚ → Prop := fun E =>
  ∀ L Λ : ℂ → ℂ, IsC E L Λ → ∀ s : ℂ, Λ s = 0 → s.re = 1
let Radial : WeierstrassCurve ℚ → Prop := fun E =>
  ∃ L : ℂ → ℂ, Euler E L ∧
    (∀ s : ℂ, 1 < s.re → DifferentiableAt ℂ L s ∧ L s ≠ 0) ∧
    ∀ r : ℕ, (r : Cardinal) ≤ (Module.rank ℤ E.toAffine.Point) →
      ∀ c : ℝ, c < r → ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        c < x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re
let Arithmetic : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic → RankBound E ∧ EllipticRH E ∧ Radial E
Arithmetic) →
    (let IsLFunction : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun p : Nat.Primes =>
        (letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
         ((E.baseChange (Padic p)).localPolynomial (PadicInt p)).eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹) (L s)
    ∀ (a b : ℤ), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → ∀ (k : ℕ), 0 < k → (∃ (E : WeierstrassCurve ℚ), E.IsElliptic ∧ ∃ u : WeierstrassCurve.VariableChange ℚ, u • E = WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ) (Int.castRingHom ℚ) ∧ ∃ L : ℂ → ℂ, IsLFunction E L ∧ analyticOrderAt L 1 = (k : ℕ∞)) → ∃ P : Fin k → (WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ) (Int.castRingHom ℚ)).toAffine.Point, ∀ v : Fin k → ℤ, (∑ i, v i • P i) = 0 → v = 0) →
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
  let IsLFunction : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun p : Nat.Primes =>
        (letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
         ((E.baseChange (Padic p)).localPolynomial (PadicInt p)).eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹) (L s)
    ∀ (a b : ℤ), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → ∀ (k : ℕ), 0 < k →
      ∀ (E : WeierstrassCurve ℚ), E.IsElliptic →
      ∀ u : WeierstrassCurve.VariableChange ℚ,
        u • E = WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ) (Int.castRingHom ℚ) →
      ∀ L : ℂ → ℂ, IsLFunction E L → analyticOrderAt L 1 = (k : ℕ∞) →
      (∃ P : Fin k → (WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ) (Int.castRingHom ℚ)).toAffine.Point,
        ∀ v : Fin k → ℤ, (∑ i, v i • P i) = 0 → v = 0) ∧
      (let S := fun w : Fin k → ℤ => 10 * (8*k) * ∑ i, (w i).natAbs ^ 2
    ∃ (R : ℝ) (c : Fin k → ℚ), 0 < R ∧ (∀ i, 200 * (k:ℝ) * R ≤ (c i:ℝ)^2) ∧
    let Q := fun (w : Fin k → ℤ) (m : Fin k → ℕ) (z y : Fin k → ℝ) =>
      (∑ i, (m i:ℝ) * (z i - (c i:ℝ) * y i)^2) + 8 * (k:ℝ) * (∑ i, (w i:ℝ) * z i)^2
    let bound := fun (w : Fin k → ℤ) (m : Fin k → ℕ) (h : ℝ) =>
      ∀ u : Fin k → ℝ, (∀ z y : Fin k → ℝ, 4 * (k:ℝ) * (∑ i, u i * y i)^2 ≤ Q w m z y) →
        4 * (k:ℝ) * (∑ i, (u i)^2) ≤ h
    ∃ (P : Fin k → (WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ) (Int.castRingHom ℚ)).toAffine.Point) (C : ℝ) (B : ℕ),
      (∀ w : Fin k → ℤ, (∑ i, w i • P i) = 0 → B ≤ S w →
        ∃ m : Fin k → ℕ, (∀ i, S w ≤ m i) ∧ (∀ i, m i ≤ 2 * S w) ∧
          bound w m ((∑ i, R * (m i:ℝ)) + C))) ∧
      (Module.rank ℤ E.toAffine.Point) ≤ (k : Cardinal)
) := by
  intro hAr hRad hShort IsLFunction a b hd k hk E hEll u hu L hL hkord
  obtain ⟨hRB, -, -⟩ := hAr E hEll
  obtain ⟨n, hn, hrank⟩ := hRB L hL
  have hnk : n = k := by exact_mod_cast hn.symm.trans hkord
  have hrank' : (Module.rank ℤ E.toAffine.Point) ≤ (k : Cardinal) := hnk ▸ hrank
  exact ⟨hRad a b hd k hk ⟨E, hEll, u, hu, L, hL, hkord⟩, hShort a b hd k hk ⟨E, hEll, u, hu, L, hL, hkord⟩, hrank'⟩
