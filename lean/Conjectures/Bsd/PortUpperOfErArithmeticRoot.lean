import Mathlib

theorem Conjectures.Bsd.PortUpperOfErArithmeticRoot : (by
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
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic → RankBound E ∧ EllipticRH E ∧ Radial E;
    (Arithmetic) →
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
      (∀ s : ℂ, 3 / 2 < s.re → L s ≠ 0) ∧
      ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧ pointRank E ≤ (a : Cardinal))) := by
  dsimp only
  intro h E hE L hL
  have he := h E hE
  refine ⟨?_,he.1 L hL⟩
  obtain ⟨F,hF,hf,_⟩ := he.2.2
  intro s hs
  have eq : L s = F s := (hL.2 s hs).unique (hF s hs)
  rw [eq]
  exact (hf s (by linarith)).2
