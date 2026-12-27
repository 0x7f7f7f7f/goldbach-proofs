import Mathlib
import Conjectures.TwinPrimes.Fqgl2ExactDoubleCuspKloostermanBound.Reduction

/-
SPDX-License-Identifier: Apache-2.0
The exact double-cusp bound of Du, Shen and Wang, Proposition 2.7.
The proof reduces both digits at infinity and sums the centered packet
estimates with the sharp Gram bounds. The remaining mean is completed at
level one. The finite and infinite spectral estimates are provided by
Conjectures.Goldbach.DswStepCuspShortBlock.
-/

theorem Conjectures.TwinPrimes.Fqgl2ExactDoubleCuspKloostermanBound : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ),
      Odd (Fintype.card F) → ψ ≠ 1 →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let resChar : Polynomial F → Polynomial F → ℂ := fun c A =>
        ψ ((A %ₘ c).coeff (c.natDegree - 1))
      let modInv : Polynomial F → Polynomial F → Polynomial F := fun x c =>
        if h : IsCoprime x c then h.choose else 0
      let Kl : Polynomial F → Polynomial F → Polynomial F → ℂ := fun c a b =>
        ∑ x ∈ (Finset.univ : Finset (Fin c.natDegree → F)).filter
          (fun x => IsCoprime (mkV c.natDegree x) c),
          resChar c (a * mkV c.natDegree x + b * modInv (mkV c.natDegree x) c)
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (r d i j : ℕ) (Q : Fin r → F) (H : Polynomial F),
          H ≠ 0 → IsCoprime (mkM r Q) H → r ≤ d → 1 ≤ i → i + j + H.natDegree ≤ 2 * d →
          ∀ f : (Fin j → F) → ℂ,
            (∑ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
              ‖∑ l : Fin j → F,
                (∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => mkM r Q ∣ mkM d c),
                  Kl (mkM d c) (H * mkV i m) (mkV j l)) * f l‖ ^ 2) ≤
            C * q ^ (2 * ((d : ℝ) +
              (((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ)) / 2 + ε * (d : ℝ))) *
              ∑ l : Fin j → F, ‖f l‖ ^ 2) := by
  classical
  intro K _ _ ψ ho hψ q mkV mkM resChar modInv Kl ε hε
  exact LongWindow.coefficients ψ ho hψ hε
