import Conjectures.Goldbach.Ogp01PrimeMass.Book008PrimeMass
import Conjectures.Goldbach.Ogp01PrimeMass.Book010Line
import Conjectures.Goldbach.Ogp01PrimeMass.Book011Series
import Conjectures.Goldbach.Ogp01PrimeMass.Book017Hecke
import Conjectures.Goldbach.Ogp01PrimeMass.RangeSums
-- SPDX-License-Identifier: Apache-2.0

/-!
The progression estimate for symmetric powers gives the non-CM second moment.
The dihedral analysis supplies the CM case in the prime-mass reduction.
-/
open Ogp01PrimeMassProof
open GLPrime GLPrime.Law

theorem Conjectures.Goldbach.Ogp01PrimeMass : (by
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
    let α := if cm a then 2/Real.pi else 8/(3*Real.pi)
    ∃ c X₀ : ℝ, 0 < c ∧ ∀ X : ℝ, X₀ ≤ X →
    c*X*(Real.log X)^(α-1)/(Real.log (Real.log X))^2 ≤ ∑ p ∈ (Finset.Ioc ⌊X/2⌋₊ ⌊X⌋₊).filter Nat.Prime, Real.log p * ‖coef k a (p+2)‖
) := by
  exact Mass.reduction Swell.rms Registry.lifts.series.primes
