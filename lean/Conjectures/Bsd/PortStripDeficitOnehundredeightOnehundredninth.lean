import Mathlib

theorem Conjectures.Bsd.PortStripDeficitOnehundredeightOnehundredninth : (by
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
      ((108 : ℕ) : Cardinal) ≤ Module.rank ℤ E.toAffine.Point →
      (∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (215 / 2 : ℝ) < x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re) ∧
      L ((94 / 93 : ℝ) : ℂ) ≠ 0 ∧ L ((93 / 92 : ℝ) : ℂ) ≠ 0 ∧
      L ((92 / 91 : ℝ) : ℂ) ≠ 0)) := by
  intro lf IsL Euler strip deficit E hE L hL hrank
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (215 / 2 : ℝ) = (↑(108 : ℕ) : ℝ) - 1 / 2 by norm_num]
    exact deficit E hE L hL 108 (by decide) hrank
  all_goals apply strip E hE L hL <;> norm_num
