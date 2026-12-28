import Mathlib

theorem Conjectures.Bsd.PortStripSextuplePoints : (by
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
    ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ L : ℂ → ℂ, IsL E L →
    ∀ s : ℂ, 1 < s.re → s.re ≤ 3/2 → L s ≠ 0) →
    (let lf : WeierstrassCurve ℚ → ℂ → Nat.Primes → ℂ := fun E s p =>
      letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
      let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
      (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let IsL : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
    let Euler : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
    ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ L : ℂ → ℂ, IsL E L →
    L (11 / 10 : ℂ) ≠ 0 ∧ L (7 / 6 : ℂ) ≠ 0 ∧ L (6 / 5 : ℂ) ≠ 0 ∧ L (5 / 4 : ℂ) ≠ 0 ∧ L (4 / 3 : ℂ) ≠ 0 ∧ L (7 / 5 : ℂ) ≠ 0)) := by
  intro H lf IsL Euler E hE L hL
  have g := H E hE L hL
  refine ⟨g _ ?_ ?_, g _ ?_ ?_, g _ ?_ ?_, g _ ?_ ?_, g _ ?_ ?_, g _ ?_ ?_⟩ <;>
    norm_num [Complex.div_re,Complex.normSq_apply]
