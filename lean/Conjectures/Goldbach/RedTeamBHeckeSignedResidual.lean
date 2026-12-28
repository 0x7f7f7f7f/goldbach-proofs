import Mathlib
import Conjectures.Goldbach.CosetBlockMostPositive
import Conjectures.Goldbach.ThetaOrthogonalResidual
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.Signed03
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.Discriminant
-- SPDX-License-Identifier: Apache-2.0

/-!
The signed fibers are estimated with eight real polynomial moments.
The arithmetic progression estimates are specialized to the discriminant,
then summed against any primitive character of sufficiently small modulus.
-/

namespace SignedDelta
open HeckeSigned HeckeResearch.DeltaAngles
open Ogp01AnglesFixedProof.GLPrime.Line

theorem recurrence (x : ℝ) (j : ℕ) : Satake.P (2*x) j = cheb j x := by
  induction j using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more j h₁ h₂ => rw [Satake.P,cheb,h₁,h₂]

theorem moment_eq_hecke (j : ℕ) : moment j = heckeWt j := by
  funext p
  rw [moment,recurrence]
  rfl

theorem eight : Small.EightTwists := by
  intro j hj hj'
  apply Small.APBound.estimate
  rw [← moment_eq_hecke]
  exact moment_small hj hj'

end SignedDelta

theorem Conjectures.Goldbach.RedTeamBHeckeSignedResidual : (
by
  classical
  exact
    let tau : ℕ → ℤ := fun n => ((Polynomial.X : Polynomial ℤ) *
      (∏ j ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24)).coeff n
    let w := fun (s : Bool) (p : ℕ) =>
      if p.Prime ∧ decide (0 ≤ tau p) = s then Real.log p else 0
    let F := fun n q r : ℕ => (Finset.range (n+1)).filter (fun k => k % q=r)
    let avg := fun (s : Bool) (n q k : ℕ) =>
      let D := F n q (k % q)
      (∑ i ∈ D, w s i)/(D.card:ℝ)
    let G := fun (s t : Bool) (n q : ℕ) =>
      ∑ k ∈ Finset.range (n+1), avg s n q k * avg t n q (n-k)
    let E := fun (s t : Bool) (n q : ℕ) =>
      ∑ k ∈ Finset.range (n+1), (w s k - avg s n q k) * (w t (n-k) - avg t n q (n-k))
    (∀ n : ℕ, 4 ≤ n → Even n → (¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p+r=n) →
      ∀ q : ℕ, 0 < q → ∀ s t : Bool, E s t n q = -(G s t n q)) ∧
    ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n →
      let Q := n/(Nat.log 2 n)^8
      let ok := fun q : ℕ => ∀ s t : Bool, (n:ℝ)/16 < G s t n q ∧
        ((¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p+r=n) → E s t n q = -(G s t n q))
      (((Finset.Ioc Q (2*Q)).filter (fun q => ¬ ok q)).card : ℝ) ≤ (Q:ℝ)/Real.log (Real.log n)) := by
  exact SignedDelta.HeckeSigned.of_tiny_twists SignedDelta.eight
