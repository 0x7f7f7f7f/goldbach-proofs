import Mathlib

theorem Conjectures.LanglandsBridges.DanusRankOneIntegralCharts : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] [IsLocalRing R] (A : Matrix (Fin 2) (Fin 2) R),
      A.det = 1 →
      let w : Matrix (Fin 2) (Fin 2) R := !![0,-1;1,0]
      ∃ (x : R) (u : Rˣ) (y : R) (b : Bool),
        A = (if b then w else 1) * !![1,x;0,1] * !![(↑(u⁻¹) : R),0;y,u.val]) := by
  intro R _ _ A hA w
  rw [Matrix.det_fin_two] at hA
  have h1 : IsUnit (A 1 1) ∨ IsUnit (A 0 1) := by
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one
      (show A 0 0 * A 1 1 + -(A 0 1 * A 1 0) = 1 by linear_combination hA) with h | h
    · exact Or.inl (isUnit_of_mul_isUnit_right h)
    · exact Or.inr (isUnit_of_mul_isUnit_left (IsUnit.neg_iff _ |>.mp h))
  rcases h1 with ⟨u, hu⟩ | ⟨u, hu⟩
  · have hc : (u:R) * (↑(u⁻¹):R) = 1 := u.mul_inv
    refine ⟨A 0 1 * ↑(u⁻¹), u, A 1 0, false, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · rw [← hu] at hA
      linear_combination (↑(u⁻¹):R) * hA - A 0 0 * hc
    · exact hu.symm
  · have hc : (u:R) * (↑(u⁻¹):R) = 1 := u.mul_inv
    refine ⟨-(A 1 1 * ↑(u⁻¹)), -u, -(A 0 0), true, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [w, Matrix.mul_apply, Fin.sum_univ_two]
    · exact hu.symm
    · rw [← hu] at hA
      linear_combination -(↑(u⁻¹):R) * hA - A 1 0 * hc
