import Conjectures.TriangleLogSaving.Za01.Basic

open Polynomial

namespace ZetaWindow

/-- An even polynomial vanishing on the real ray has every coefficient zero.
We allow complex coefficients so the same argument applies to conjugate differences. -/
theorem even_coeff_zero {m : ℕ} {a : Fin (m + 1) → ℂ}
    (h : ∀ x : ℝ, 1 ≤ x → (∑ i, a i * (x : ℂ) ^ (2 * i.val)) = 0) :
    ∀ i, a i = 0 := by
  let p : Polynomial ℂ := ∑ i, monomial (2 * i.val) (a i)
  have hp : p = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply ((Set.Ici_infinite (1 : ℝ)).image Complex.ofReal_injective.injOn).mono
    rintro _ ⟨x, hx, rfl⟩
    change p.eval (x : ℂ) = 0
    simpa only [p, eval_finsetSum, eval_monomial] using h x hx
  intro i
  calc
    a i = p.coeff (2 * i.val) := by
      unfold p
      rw [finsetSum_coeff, Finset.sum_eq_single i]
      · exact (coeff_monomial_same _ _).symm
      · intro j _ hji
        apply coeff_monomial_of_ne
        omega
      · simp
    _ = 0 := by rw [hp, coeff_zero]

end ZetaWindow
