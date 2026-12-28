import Mathlib

theorem Conjectures.Bsd.PortArithmeticRadialTwentytwoTwentythird : (by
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
    (∀ E : WeierstrassCurve ℚ, E.IsElliptic →
      ((22 : ℕ) : Cardinal) ≤ Module.rank ℤ E.toAffine.Point →
      ∃ L : ℂ → ℂ,
        (∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          0 < x ∧ x < 1 / 23 ∧
            43 / 2 < x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re) ∧
        Euler E L ∧
        DifferentiableAt ℂ L ((21 / 20 : ℝ) : ℂ) ∧ L ((21 / 20 : ℝ) : ℂ) ≠ 0)) := by
  intro lf IsL Euler IsC RankBound EllipticRH Radial Arithmetic h E hell hrank
  obtain ⟨-, -, hRad⟩ := h E hell
  obtain ⟨L, hEuler, hDiff, hRadial⟩ := hRad
  have hpt := hDiff ((21 / 20 : ℝ) : ℂ) (by simp only [Complex.ofReal_re]; norm_num)
  have hev := hRadial 22 hrank (43 / 2) (by norm_num)
  refine ⟨L, ?_, hEuler, hpt.1, hpt.2⟩
  filter_upwards [hev, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 / 23 by norm_num))] with x hx hx0 hx23
  exact ⟨hx0, hx23, hx⟩
