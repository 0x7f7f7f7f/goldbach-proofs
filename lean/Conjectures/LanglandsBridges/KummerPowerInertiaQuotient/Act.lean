import Mathlib

namespace InQuot

theorem orbit {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (d : ℕ) (t : Kˣ) (hd : 0 < d)
    (hi : Irreducible ((Polynomial.X : Polynomial K) ^ d - Polynomial.C (t : K))) :
    (∃ u : Ω, u ^ d = algebraMap K Ω (t : K)) ∧
    ∀ u w : Ω, u ^ d = algebraMap K Ω (t : K) → w ^ d = algebraMap K Ω (t : K) →
      ∃ σ : Ω ≃ₐ[K] Ω, σ u = w := by
  let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  refine ⟨IsAlgClosed.exists_pow_nat_eq _ hd, ?_⟩
  intro u w hu hw
  have hroot : Polynomial.aeval w ((Polynomial.X : Polynomial K) ^ d - Polynomial.C (t : K)) = 0 := by
    simp [hw]
  have hmin := minpoly.eq_of_irreducible_of_monic hi hroot
    (Polynomial.monic_X_pow_sub_C _ hd.ne')
  apply minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic (R := K) w)
  rw [← hmin]
  simp [hu]

end InQuot
