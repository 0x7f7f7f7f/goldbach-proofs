import Conjectures.Bsd.PortErStripZeroFree.L118
import Conjectures.Bsd.PortErStripZeroFree.RationalEuler

/-
This file includes material adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0. Added proofs for the rational specialization and the Euler product.
-/

namespace HWLink

theorem critical_from_gln (h : GaussianFoundations.EllipticCurves.Theorems.{0}) :
    rationalCritical := by
  intro E he
  obtain ⟨F, hf, hd, hz, _⟩ := (h ℚ E).riemann
  exact ⟨F, fun s hs => (hf s hs).2, hd, hz⟩

theorem strip_from_gln (h : GaussianFoundations.EllipticCurves.Theorems.{0}) :
    stripTarget :=
  strip_of_rationalCritical (critical_from_gln h)

end HWLink

theorem Conjectures.Bsd.PortErStripZeroFree : (by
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
    ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ L : ℂ → ℂ, IsL E L →
    ∀ s : ℂ, 1 < s.re → s.re ≤ 3/2 → L s ≠ 0) := by
  exact HWLink.strip_from_gln GaussianFoundations.Fourth.elliptic_curves
