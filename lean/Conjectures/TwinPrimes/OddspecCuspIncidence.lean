import Mathlib
import Conjectures.TwinPrimes.OddspecCuspIncidence.Operators

/-
SPDX-License-Identifier: Apache-2.0
The centered incidence operator at arbitrary level. We bound the determinant
kernel on nonzero rows and all columns, then use the inverse Fourier transfer.
-/
theorem Conjectures.TwinPrimes.OddspecCuspIncidence : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let dig := fun (k : ℕ) (c a : Polynomial F) (t : Fin k) =>
        ((Polynomial.X ^ (t : ℕ) * a) %ₘ c).coeff (c.natDegree-1)
      let T := fun (Q H : Polynomial F) (d i j : ℕ) (f : (Fin j → F) → ℂ) (v : Fin i → F) =>
        ∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Q ∣ mkM d c),
          ∑ a : Fin d → F, ∑ e : Fin d → F,
            if mkM d c ∣ mkV d a * mkV d e - H ∧ dig i (mkM d c) (mkV d a) = v
            then f (dig j (mkM d c) (mkV d e)) else 0
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (r d i j : ℕ) (Q : Fin r → F) (H : Polynomial F),
          H ≠ 0 → IsCoprime (mkM r Q) H → r ≤ d → 1 ≤ i → i + j + H.natDegree ≤ 2 * d →
          ∀ f : (Fin j → F) → ℂ,
            let y := T (mkM r Q) H d i j f
            let mean := (∑ v, y v) / (q : ℂ)^i
            (∑ v, ‖y v - mean‖^2) ≤
              C * q ^ (2 * (d : ℝ) - (i : ℝ) - (j : ℝ) +
                ((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ) + 2 * ε * (d : ℝ)) *
                  ∑ l : Fin j → F, ‖f l‖ ^ 2) := by
  classical
  intro K _ _ ho q mkV mkM dig T ε hε
  exact IncidenceWindow.incidence_bound ho hε
