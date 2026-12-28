import Conjectures.Goldbach.Ogp01Rms.Book002Engine
import Conjectures.Goldbach.Ogp01Rms.RangeSums
-- SPDX-License-Identifier: Apache-2.0

/-!
A sharp progression bound for the higher symmetric powers supplies the major arcs.
The first four degrees and the minor arcs use separate estimates.
-/
open Ogp01RmsProof
open GLPrime GLPrime.Law

theorem Conjectures.Goldbach.Ogp01Rms : (by
  classical
  exact
    let B := fun f : ℕ → ℂ => (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) ∧
      ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a*b) = f a * f b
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
    ∃ C X₀ : ℝ, 0 < C ∧ ∀ X : ℝ, X₀ ≤ X → ∀ (g : ℕ → ℂ) (m : ℕ), B g → 1 ≤ m → (m : ℝ) ≤ (Real.log (Real.log X))^2 →
    let U := fun p => ∑ i ∈ Finset.range (m+1), Complex.exp (Complex.I * θ p * ((m : ℝ)-2*i))
    (∑ h ∈ Finset.Icc 1 ⌊X⌋₊, ‖∑ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter (fun p => Nat.Prime p ∧ ¬ p ∣ N), Real.log p * U p * g (p+h)‖^2) ≤
    C*((m : ℝ)+1)^2 * X^3 / Real.log X
) := by
  exact rms_iff.mp Swell.rms
