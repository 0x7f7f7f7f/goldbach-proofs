import Conjectures.Goldbach.Ogp01Holomorphic.Local28
-- SPDX-License-Identifier: Apache-2.0

/-!
The prime trace estimate applies in each fixed even symmetric degree.
Its Mellin transform gives the germs used to majorize the prime harmonic mean.
The CM case and the shift estimates are uniform in the issued ranges.
-/

open CurveBSD.BSDSpec

theorem Conjectures.Goldbach.Ogp01Holomorphic : (by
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
    let τ := fun (C : ℝ) (n : ℕ) => ∏ p ∈ n.primeFactors, ∏ j ∈ Finset.range (n.factorization p), (C+j)/(j+1 : ℝ)
    let mult := fun g : ℕ → ℂ => ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → g (m*n) = g m*g n
    let α := if cm a then 2/Real.pi else 8/(3*Real.pi)
    ∀ B C ε : ℝ, 0 ≤ B → 1 ≤ C → 0 < ε → ∃ K X₀ : ℝ, 0 < K ∧
    ∀ (X : ℝ) (h b : ℤ) (q : ℕ) (I : Finset ℕ) (g : ℕ → ℂ), X₀ ≤ X → 0 < |h| → (|h| : ℝ) ≤ X →
    1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → (∀ n ∈ I, 1 ≤ n ∧ (n : ℝ) ≤ X) → Set.OrdConnected (I : Set ℕ) →
    mult g → (∀ n : ℕ, 0 < n → ‖g n‖ ≤ τ C n) →
    ‖∑ n ∈ I.filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (q : ℤ)] ∧ 0 < (n : ℤ)+h),
      coef k a n * g ((n : ℤ)+h).toNat‖ ≤ K*(X/q)*Real.log X ^ (α-2+ε)
) := by
  apply GLPrime.Goals.trace_holomorphic
  refine ⟨Trace.standard ℚ,?_⟩
  intro ℓ Γ E _ _ _ _ _ _ _ _ T r
  exact Trace.Run.mild r
