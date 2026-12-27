import Mathlib.NumberTheory.Padics.LocalField
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.NormNum
open Filter Topology

theorem Conjectures.Bsd.PortRadialOfErArithmeticRoot : (by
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
    (∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ L : ℂ → ℂ, IsL E L →
    ∀ r : ℕ, 0 < r → (r : Cardinal) ≤ Module.rank ℤ E.toAffine.Point →
     ∀ᶠ x : ℝ in (nhdsWithin (0 : ℝ) (Set.Ioi 0)), (r:ℝ) - 1/2 < (fun x : ℝ => x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re) x)) := by
  intro lf IsL Euler IsC RankBound EllipticRH Radial Arithmetic h E inst L hL r _ hr
  obtain ⟨F,he,hd,hb⟩ := (h E inst).2.2
  let U := {s : ℂ | 1 < s.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have ha : DifferentiableOn ℂ F U := fun s hs => (hd s hs).1.differentiableWithinAt
  have eq : L =ᶠ[𝓝 (2 : ℂ)] F := by
    filter_upwards [(isOpen_lt (continuous_const (y := (3/2 : ℝ)))
      Complex.continuous_re).mem_nhds (show (2:ℂ) ∈ {s : ℂ | 3/2 < s.re} by norm_num)] with s hs
    exact (hL.2 s hs).unique (he s hs)
  have hu : Set.EqOn L F U :=
    (hL.1.differentiableOn.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
      (ha.analyticOnNhd ho) (convex_halfSpace_re_gt 1).isPreconnected
      (show (2 : ℂ) ∈ U by norm_num [U]) eq
  filter_upwards [hb r hr ((r : ℝ)-1/2) (by linarith),self_mem_nhdsWithin] with x hx hp
  have hpos : 0 < x := hp
  have hz : 1 + (x : ℂ) ∈ U := by simp [U,hpos]
  have hne : L =ᶠ[𝓝 (1+(x:ℂ))] F := by
    filter_upwards [ho.mem_nhds hz] with _ h' using hu h'
  rw [hne.deriv_eq,hu hz]
  exact hx
