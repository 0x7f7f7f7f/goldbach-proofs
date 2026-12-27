import Conjectures.Bsd.ClosureSeedEc01b
import Conjectures.Bsd.ClosureBridgeLowerMega.FrozenTargets
import Conjectures.Bsd.LfunctionRational.Part106
import Conjectures.Bsd.ClosureExportRadcomC07C08

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

open Filter
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.Classic

namespace Conjectures.Bsd.RankLowerIndependentRational

open Conjectures.Bsd.SeedEC
noncomputable def tr (E : Curve) := EC.curveTrace E.integral

abbrev HasOrder (W : Curve) (a : ℕ) := BridgeLowerMega.HasOrder W.a W.b a

open Polynomial in
theorem eventually_trace {E : WeierstrassCurve ℚ} {W : Curve}
    (u : WeierstrassCurve.VariableChange ℚ) (heq : u • E = W.weier ℚ)
    {A : Atlas} (hA : ∀ p : Nat.Primes,
      (E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val) = A.poly p) :
    ∀ᶠ p in cofinite, (tr W) p = A.trace p := by
  have h : W.integral.Δ ≠ 0 := by
    rw [Curve.integral_delta]
    exact mul_ne_zero (by norm_num) W.disc
  filter_upwards [OAI.NumberTheory.RankCircuits.HW.eventually_lp h u heq] with p hp
  have hp' : A.poly p =
      1 - C ((tr W) p) * X + C (p.val : ℤ) * X^2 :=
    (hA p).symm.trans hp
  have := congrArg (fun r => r.coeff 1) hp'.symm
  simpa [Atlas.poly, coeff_X_pow] using this

theorem exists_atlas (modularity : XL.Modularity) (E : Curve) :
    ∃ A : Atlas, A.Strong ∧ ∀ᶠ p in cofinite, (tr E) p = A.trace p := by
  have hel : (E.weier ℚ).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, Curve.weier, WeierstrassCurve.map_Δ,
      Curve.integral_delta, isUnit_iff_ne_zero]
    exact Int.cast_ne_zero.mpr (mul_ne_zero (by norm_num) E.disc)
  obtain ⟨A,hA,hpoly⟩ := modularity (E.weier ℚ) hel
  exact ⟨A,hA,eventually_trace 1 (one_smul ..) hpoly⟩

end Conjectures.Bsd.RankLowerIndependentRational

/-!
# Analytic interface to the packet energy proof

Ramps here are centered, reflected at zero. The even ramps have no
shift at zero; their second derivatives are symmetric pairs of point
masses away from zero.
-/

section

noncomputable section

namespace Conjectures.Bsd.RankLowerIndependentRational

open Conjectures.Bsd.SeedC07 (logPrime)

/-- Ramp sum on first and second prime powers over the prime set `S`.

The sums are locally finite.
-/
def ramps (S : Set Nat.Primes) (b : Nat.Primes → ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' p : S, ∑ j ∈ Finset.Icc 1 2,
    let y := (j : ℕ) * logPrime p
    logPrime p * Real.exp (-y/2) * b p j * max (|x| - y) 0

/-- Difference bound up to bounded oscillations. -/
def Coarse (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, |f x - f y| ≤ C * (1 + |x-y|)

/-- Normalized power traces in the cases `j=1` and `j=2` we use. -/
def pairTrace (tr : Nat.Primes → ℤ) (p : Nat.Primes) (j : ℕ) : ℝ :=
  let t : ℝ := tr p / Real.sqrt p.val
  if j = 1 then t else t^2 - 2

/-- Leading ramps up to bounded oscillations + Lipschitz errors.
Analytic input on zeta and on the elliptic L-function respectively. -/
structure RampLaw (tr : Nat.Primes → ℤ) (a : ℕ) : Prop where
  scalar (S : Set Nat.Primes) (h : Sᶜ.Finite) :
    Coarse (fun x => ramps S (fun _ _ => 1) x -
      4 * (Real.exp (x/2) + Real.exp (-x/2)))
  elliptic (S : Set Nat.Primes) (h : Sᶜ.Finite) :
    Coarse (fun x => ramps S (pairTrace tr) x + a * x^2 / 2)

end Conjectures.Bsd.RankLowerIndependentRational

/-!
# Energy tasks
-/

namespace Conjectures.Bsd.RankLowerIndependentRational

open Conjectures.Bsd.SeedEC

class AnalyticInput : Prop where
  ramps {W : Curve} {a : ℕ} : HasOrder W a → RampLaw (tr W) a

end Conjectures.Bsd.RankLowerIndependentRational
