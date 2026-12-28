import Conjectures.Goldbach.Ogp01AnglesFixed.Book009Series
import Conjectures.Goldbach.Ogp01AnglesFixed.Book017Hecke
import Conjectures.Goldbach.Ogp01AnglesFixed.RangeSums
-- SPDX-License-Identifier: Apache-2.0

/-!
Uniform progression estimates for the angular moments and the fixed-shift sieve.
-/
open Ogp01AnglesFixedProof
open GLPrime GLPrime.Law

theorem Conjectures.Goldbach.Ogp01AnglesFixed : (by
  classical
  exact
    let cusp := fun (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ) =>
      let t := fun (z : ℂ) (n : ℕ) => a n * Complex.exp (2*Real.pi*Complex.I*n*z)
      let F := fun z => ∑' n, t z n
      a 0 = 0 ∧ a 1 = 1 ∧ (∀ z : ℂ, 0 < z.im → Summable (t z)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 < z.im → ‖F z‖ * z.im^((k : ℝ)/2) ≤ C) ∧
      (∀ u v w d : ℤ, u*d-v*w=1 → (N : ℤ) ∣ w → ∀ z : ℂ, 0 < z.im →
        F ((u*z+v)/(w*z+d)) = χ (d : ZMod N) * (w*z+d)^k * F z) ∧
      (∀ m n : ℕ, 0 < m → 0 < n → a m * a n =
        ∑ r ∈ (Nat.gcd m n).divisors, χ r * (r : ℂ)^(k-1) * a (m*n/(r^2)))
    let cm := fun (a : ℕ → ℂ) => ∃ q : ℕ, 1 ≤ q ∧ ∃ ψ : DirichletCharacter ℂ q, ψ ≠ 1 ∧ ψ^2 = 1 ∧
      ∃ M : ℕ, ∀ p : ℕ, M ≤ p → Nat.Prime p → a p * ψ p = a p
    let coef := fun (k : ℕ) (a : ℕ → ℂ) (n : ℕ) => a n / Complex.ofReal (Real.rpow n (((k : ℝ)-1)/2))
    ∀ (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ), 0 < N → 2 ≤ k → cusp N k χ a →
    ¬ cm a →
    ∀ (ζ : ℂ → ℂ) (θ : ℕ → ℝ),
    (∀ p : ℕ, Nat.Prime p → ¬ p ∣ N → ζ (χ p)^2 = χ p ∧ 0 ≤ θ p ∧ θ p ≤ Real.pi ∧
      (2 : ℂ) * Real.cos (θ p) * ζ (χ p) = coef k a p) →
    let ST := fun J : Set ℝ => (∫ x in J, (2/Real.pi)*(Real.sin x)^2)
    ∀ h : ℤ, h ≠ 0 → ∃ C X₀ : ℝ, 0 < C ∧ ∀ X : ℝ, X₀ ≤ X →
    let y := Real.log (Real.log X)
    let v := y/4
    let A := fun n : ℕ => ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Real.exp (Real.log X ^ (1/4 : ℝ))), n.factorization p
    ∀ (J : Set ℝ) (j : ℤ), Set.OrdConnected J → J ⊆ Set.Icc 0 Real.pi →
    let P := (Finset.Icc 2 ⌊X⌋₊).filter (fun p : ℕ => Nat.Prime p ∧ ¬ p ∣ N ∧ θ p ∈ J ∧ 0 < (p : ℤ)+h ∧ (A ((p : ℤ)+h).toNat : ℤ) = j)
    |(∑ p ∈ P, Real.log p)/X - ST J * Real.exp (-((j : ℝ)-v)^2/(2*v))/Real.sqrt (2*Real.pi*v)| ≤ C/y
) := by
  exact fixed_reduction (fun _ hN _ hh => Trunc.main hN hh) Swell.broad.fixed
