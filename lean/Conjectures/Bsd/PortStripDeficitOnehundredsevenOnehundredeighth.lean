import Mathlib

theorem Conjectures.Bsd.PortStripDeficitOnehundredsevenOnehundredeighth : (by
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
    (∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ L : ℂ → ℂ, IsL E L →
      ∀ s : ℂ, 1 < s.re → s.re ≤ 3 / 2 → L s ≠ 0) →
    (∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ L : ℂ → ℂ, IsL E L →
      ∀ r : ℕ, 0 < r → ((r : ℕ) : Cardinal) ≤ Module.rank ℤ E.toAffine.Point →
        ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          (r : ℝ) - 1 / 2 < x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re) →
    (∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ L : ℂ → ℂ, IsL E L →
      ((107 : ℕ) : Cardinal) ≤ Module.rank ℤ E.toAffine.Point →
      (∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (213 / 2 : ℝ) < x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re) ∧
      L ((93 / 92 : ℝ) : ℂ) ≠ 0 ∧ L ((92 / 91 : ℝ) : ℂ) ≠ 0 ∧
      L ((91 / 90 : ℝ) : ℂ) ≠ 0)) := by
  intro lf IsL Euler strip lower E hE L hL hr
  have hl := lower E hE L hL 107 (by decide) hr
  rw [show ((107 : ℕ) : ℝ) - 1 / 2 = (213 / 2 : ℝ) by norm_num] at hl
  refine ⟨hl, ?_, ?_, ?_⟩
  · exact strip E hE L hL (↑(93 / 92 : ℝ)) (by rw [Complex.ofReal_re]; norm_num)
      (by rw [Complex.ofReal_re]; norm_num)
  · exact strip E hE L hL (↑(92 / 91 : ℝ)) (by rw [Complex.ofReal_re]; norm_num)
      (by rw [Complex.ofReal_re]; norm_num)
  · exact strip E hE L hL (↑(91 / 90 : ℝ)) (by rw [Complex.ofReal_re]; norm_num)
      (by rw [Complex.ofReal_re]; norm_num)
