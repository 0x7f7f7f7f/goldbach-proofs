import Mathlib

theorem Conjectures.Bsd.PortRankEqualityOfIdentityRational : (by
  classical
  exact
    let localFactor : (E : WeierstrassCurve.Affine ℚ) → ℂ → Nat.Primes → ℂ :=
      fun E s p =>
        letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
        let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
        (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let IsLFunction : (E : WeierstrassCurve.Affine ℚ) → (ℂ → ℂ) → Prop :=
      fun E L => Differentiable ℂ L ∧
        ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)
    let pointRank : WeierstrassCurve.Affine ℚ → Cardinal.{0} :=
      fun E => Module.rank ℤ E.Point;
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], (∃! L : ℂ → ℂ, IsLFunction E L) ∧ ∀ L : ℂ → ℂ, IsLFunction E L → ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧ pointRank E = (a : Cardinal)) →
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      ∀ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) →
        pointRank E = (a : Cardinal) ∧ (∃! L : ℂ → ℂ, IsLFunction E L))) := by
  intro _ _ _ h E _ L u a e
  obtain ⟨b,f,t⟩ := (h E).2 L u
  have : b = a := by exact_mod_cast f.symm.trans e
  exact ⟨this ▸ t,(h E).1⟩
