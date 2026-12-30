import Mathlib

theorem Conjectures.LanglandsBridges.DanusCubicNegativeKernelDescent : (by
  classical
  exact
    ∀ (k K : Type) [Field k] [CharP k 3] [Field K] [Algebra k K]
      (c : k) (s : K),
      (¬ ∃ x : k, x^3 = c) → s^3 = algebraMap k K c →
      let w : Fin 3 → K := ![s^2, -2*s, 1]
      LinearIndependent k w ∧
        ∀ (I : Type) (A : Matrix I (Fin 3) k),
          (A.map (algebraMap k K)).mulVec w = 0 → A = 0) := by
  intro k K _ _ _ _ c s hc hs w
  have h3 : (3:k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 3
  have h2 : (2:k) ≠ 0 := by
    intro h
    exact one_ne_zero (α := k) (by linear_combination h3 - h)
  have hirr : Irreducible (Polynomial.X^3 - Polynomial.C c : Polynomial k) :=
    X_pow_sub_C_irreducible_of_prime Nat.prime_three (fun b hb => hc ⟨b, hb⟩)
  have hmin : Polynomial.X^3 - Polynomial.C c = minpoly k s := by
    apply minpoly.eq_of_irreducible_of_monic hirr
    · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hs, sub_self]
    · exact Polynomial.monic_X_pow_sub_C c three_ne_zero
  have key : ∀ g : Fin 3 → k, algebraMap k K (g 0) * s^2 + algebraMap k K (g 1) * (-2*s) +
      algebraMap k K (g 2) = 0 → g = 0 := by
    intro x hx
    obtain ⟨P, hP⟩ : ∃ P : Polynomial k, P = Polynomial.C (x 0) * Polynomial.X^2 +
      Polynomial.C (-2 * x 1) * Polynomial.X + Polynomial.C (x 2) := ⟨_, rfl⟩
    have h1 : Polynomial.aeval s P = 0 := by
      rw [hP, ← hx]
      simp only [map_add, map_mul, map_neg, map_ofNat, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      ring
    have h4 := minpoly.dvd k s h1
    rw [← hmin] at h4
    have h5 : P = 0 := by
      apply Polynomial.eq_zero_of_dvd_of_natDegree_lt h4
      rw [Polynomial.natDegree_X_pow_sub_C, hP]
      exact lt_of_le_of_lt Polynomial.natDegree_quadratic_le (by norm_num)
    have c0 : (Polynomial.C (x 0) * Polynomial.X^2 +
      Polynomial.C (-2 * x 1) * Polynomial.X + Polynomial.C (x 2)).coeff 0 = 0 := by rw [← hP, h5]; rfl
    have c1 : (Polynomial.C (x 0) * Polynomial.X^2 +
      Polynomial.C (-2 * x 1) * Polynomial.X + Polynomial.C (x 2)).coeff 1 = 0 := by rw [← hP, h5]; rfl
    have c2 : (Polynomial.C (x 0) * Polynomial.X^2 +
      Polynomial.C (-2 * x 1) * Polynomial.X + Polynomial.C (x 2)).coeff 2 = 0 := by rw [← hP, h5]; rfl
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at c0 c1 c2
    norm_num at c0 c1 c2
    funext i
    fin_cases i
    · exact c2
    · exact c1.resolve_left h2
    · exact c0
  refine ⟨?_, fun I A hA => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_three] at hg
    simp only [Algebra.smul_def] at hg
    have h5 : algebraMap k K (g 2) * 1 = algebraMap k K (g 2) := mul_one _
    have := key g (by rw [← h5]; exact hg)
    rw [this]
    rfl
  · ext i j
    have h1 := congrFun hA i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1
    have h5 : algebraMap k K (A i 2) * 1 = algebraMap k K (A i 2) := mul_one _
    exact congrFun (key (A i) (by rw [← h5]; exact h1)) j
