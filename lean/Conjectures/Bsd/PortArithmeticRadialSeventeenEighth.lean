import Mathlib

theorem Conjectures.Bsd.PortArithmeticRadialSeventeenEighth : (by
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
      ((17 : ℕ) : Cardinal) ≤ Module.rank ℤ E.toAffine.Point →
      ∃ L : ℂ → ℂ, Euler E L ∧
        DifferentiableAt ℂ L ((16 / 15 : ℝ) : ℂ) ∧ L ((16 / 15 : ℝ) : ℂ) ≠ 0 ∧
        ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          0 < x ∧ x < 1 / 18 ∧
            127 / 8 < x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re)) := by
  intro _lf _isL _euler _isC _rb _rh _radial _arith h E hE hrank
  obtain ⟨-, -, L, hEuler, hdiff, hrad⟩ := h E hE
  have hpoint := hdiff ((16 / 15 : ℝ) : ℂ) (by simp; norm_num)
  have hbound := hrad 17 hrank (127 / 8) (by norm_num)
  have hlt : ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), x < 1 / 18 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 18))
  have hpos : ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < x :=
    eventually_nhdsWithin_of_forall (fun x hx => hx)
  refine ⟨L, hEuler, hpoint.1, hpoint.2, ?_⟩
  filter_upwards [hbound, hlt, hpos] with x hx1 hx2 hx3
  exact ⟨hx3, hx2, hx1⟩
