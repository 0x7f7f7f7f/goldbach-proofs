import Mathlib

theorem Conjectures.Bsd.PortArithmeticRadialSixtythreeSixtyfourth : (by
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
    (∀ E : WeierstrassCurve ℚ, E.IsElliptic →
      ∃ L : ℂ → ℂ, Euler E L ∧
        (∀ s : ℂ, 1 < s.re → DifferentiableAt ℂ L s ∧ L s ≠ 0) ∧
        ∀ r : ℕ, ((r : ℕ) : Cardinal) ≤ Module.rank ℤ E.toAffine.Point →
          ∀ c : ℝ, c < r → ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
            c < x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re) →
    (∀ E : WeierstrassCurve ℚ, E.IsElliptic →
      ((63 : ℕ) : Cardinal) ≤ Module.rank ℤ E.toAffine.Point →
      ∃ L : ℂ → ℂ, Euler E L ∧
        (∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          (125 / 2 : ℝ) < x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re) ∧
        DifferentiableAt ℂ L ((63 / 60 : ℝ) : ℂ) ∧ L ((63 / 60 : ℝ) : ℂ) ≠ 0)) := by
  
  dsimp only
  intro h E hE h63
  obtain ⟨L, hEuler, hdiff, hgrow⟩ := h E hE
  refine ⟨L, hEuler, ?_, ?_, ?_⟩
  · exact hgrow 63 h63 (125 / 2) (by norm_num)
  · have hre : (1 : ℝ) < 63 / 60 := by norm_num
    exact (hdiff ((63 / 60 : ℝ) : ℂ) (by simpa using hre)).1
  · have hre : (1 : ℝ) < 63 / 60 := by norm_num
    exact (hdiff ((63 / 60 : ℝ) : ℂ) (by simpa using hre)).2
