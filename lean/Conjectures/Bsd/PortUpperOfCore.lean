import Mathlib
import Conjectures.Bsd.NonvanishingRational

theorem Conjectures.Bsd.PortUpperOfCore : (by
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
      fun E => Module.rank ℤ E.Point
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      ∀ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) → pointRank E ≤ (a : Cardinal)) →
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      (∀ s : ℂ, 3 / 2 < s.re → L s ≠ 0) ∧
      ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧ pointRank E ≤ (a : Cardinal))) := by
  intro localFactor IsLFunction pointRank core E _ L hL
  have hne : L 2 ≠ 0 :=
    Conjectures.Bsd.NonvanishingRational E L hL 2 (by norm_num)
  have htop : analyticOrderAt L 1 ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have ha : AnalyticOnNhd ℂ L Set.univ :=
      fun z _ => hL.1.analyticAt z
    have e : L = fun _ => (0 : ℂ) :=
      ha.eq_of_eventuallyEq analyticOnNhd_const (z₀ := (1 : ℂ)) htop
    exact hne (congrFun e 2)
  obtain ⟨a, hk⟩ := ENat.ne_top_iff_exists.mp htop
  exact ⟨fun s hs => Conjectures.Bsd.NonvanishingRational E L hL s hs,
    a, hk.symm, core E L hL a hk.symm⟩
