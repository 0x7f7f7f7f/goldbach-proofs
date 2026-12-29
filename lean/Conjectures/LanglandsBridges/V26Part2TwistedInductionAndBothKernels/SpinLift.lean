import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SpinAlgebra

/-!
Two affine charts suffice to construct the intertwiner. Its first column
also detects its determinant modulo squares, including in characteristic
two.
-/

namespace TJ.Spin

variable {k : Type} [Field k]

theorem Rel.first_squares {d : k} {X : M3 k} {D : M2 k} (h : Rel d X D) (hd : d ≠ 0) :
    D 0 0 ^ 2 = X 0 0 * D.det ∧ D 1 0 ^ 2 = (-d * X 1 0) * D.det := by
  have he := h (Pi.single 0 1)
  rw [X.mulVec_single_one] at he
  have hs : d • ad d (Pi.single 0 1) = !![(0:k), 1; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ad, hd]
  have hu : d • ad d (X.col 0) =
      !![d * X 2 0, X 0 0; d * X 1 0, -(d * X 2 0)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ad]
    field_simp
  have hm : D * !![(0:k), 1; 0, 0] =
      !![d * X 2 0, X 0 0; d * X 1 0, -(d * X 2 0)] * D := by
    rw [← hs, ← hu, Matrix.mul_smul, Matrix.smul_mul, he]
  have h₀₀ := congrArg (fun M : M2 k => M 0 0) hm
  have h₀₁ := congrArg (fun M : M2 k => M 0 1) hm
  have h₁₀ := congrArg (fun M : M2 k => M 1 0) hm
  have h₁₁ := congrArg (fun M : M2 k => M 1 1) hm
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h₀₀ h₀₁ h₁₀ h₁₁
  rw [Matrix.det_fin_two]
  constructor
  · linear_combination D 0 0 * h₀₁ - D 0 1 * h₀₀
  · linear_combination D 1 0 * h₁₁ - D 1 1 * h₁₀

private theorem col_killed {d : k} {u : Vec k} (hd : d ≠ 0) (hu : Q d u = 0) (j : Fin 2) :
    (ad d u).mulVec ((ad d u).col j) = 0 := by
  have he : ad d u * ad d u = 0 := by rw [ad_square hd, hu, zero_div, zero_smul]
  exact congrArg (fun M : M2 k => M.col j) he

variable (d : k) (X : M3 k) (hd : d ≠ 0) (hdet : X.det = 1)
  (hQ : ∀ x, Q d (X.mulVec x) = Q d x)

include hd hdet hQ in
theorem lift_first (hx : X 0 0 ≠ 0) : ∃ D : M2 k, D.det = X 0 0 ∧ Rel d X D := by
  have h := frame_of d X hdet hQ
  let z := d • (ad d (X.col 0)).col 1
  have hz : (ad d (X.col 0)).mulVec z = 0 := by
    rw [Matrix.mulVec_smul, col_killed hd h.first, smul_zero]
  let D := liftMatrix (ad d (X.col 1)) z
  have hD : Rel d X D := liftMatrix_rel hd X h z hz
  have h₀ : D 0 0 = X 0 0 := by
    simp [D, liftMatrix, z, ad]
    field_simp
  have hs := (hD.first_squares hd).1
  rw [h₀, sq] at hs
  exact ⟨D, mul_left_cancel₀ hx hs.symm, hD⟩

include hd hdet hQ in
theorem exists_lift : ∃ D : M2 k, D.det ≠ 0 ∧ Rel d X D := by
  have h := frame_of d X hdet hQ
  rcases h.nonzero hd with hx | hx
  · obtain ⟨D, hD, hr⟩ := lift_first d X hd hdet hQ hx
    exact ⟨D, hD.symm ▸ hx, hr⟩
  · let z := (ad d (X.col 0)).col 0
    let D := liftMatrix (ad d (X.col 1)) z
    have hD : Rel d X D := liftMatrix_rel hd X h z (col_killed hd h.first 0)
    have h₁ : D 1 0 ≠ 0 := hx
    refine ⟨D, ?_, hD⟩
    intro hz
    have hs := (hD.first_squares hd).2
    rw [hz, mul_zero] at hs
    exact (pow_ne_zero _ h₁) hs

include hd hdet hQ in
theorem exists_unit_lift : ∃ D : M2 k, IsUnit D ∧ Rel d X D := by
  obtain ⟨D, hD, hr⟩ := exists_lift d X hd hdet hQ
  exact ⟨D, (Matrix.isUnit_iff_isUnit_det D).2 (isUnit_iff_ne_zero.mpr hD), hr⟩

private theorem compare_sq {a b m x y : k} (ha : a ≠ 0) (hb : b ≠ 0) (hm : m ≠ 0)
    (hx : x ^ 2 = m * a) (hy : y ^ 2 = m * b) :
    ∃ t : k, t ≠ 0 ∧ a = t ^ 2 * b := by
  have hx' : x ≠ 0 := fun h => mul_ne_zero hm ha (by rw [← hx, h, sq, zero_mul])
  have hy' : y ≠ 0 := fun h => mul_ne_zero hm hb (by rw [← hy, h, sq, zero_mul])
  refine ⟨x / y, div_ne_zero hx' hy', ?_⟩
  rw [div_pow, hx, hy]
  field_simp

include hd in
theorem det_square (D E : M2 k) (hD : D.det ≠ 0) (hE : E.det ≠ 0)
    (hrD : Rel d X D) (hrE : Rel d X E) :
    ∃ t : k, t ≠ 0 ∧ D.det = t ^ 2 * E.det := by
  obtain ⟨h₀, h₁⟩ := hrD.first_squares hd
  obtain ⟨g₀, g₁⟩ := hrE.first_squares hd
  by_cases hm : X 0 0 = 0
  · have hn : -d * X 1 0 ≠ 0 := by
      intro h
      rw [hm, zero_mul] at h₀
      rw [h, zero_mul] at h₁
      exact hD (by rw [Matrix.det_fin_two, sq_eq_zero_iff.mp h₀, sq_eq_zero_iff.mp h₁]; ring)
    exact compare_sq hD hE hn h₁ g₁
  · exact compare_sq hD hE hm h₀ g₀

end TJ.Spin
