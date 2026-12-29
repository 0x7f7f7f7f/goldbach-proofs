import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SpinValue

/-! A sign change on the last coordinate preserves the spin value.
Its action on an intertwiner is conjugation by diag(t,1), with t²=1. -/

namespace TJ.Spin

variable {k : Type} [Field k]

def sign3 (t : k) : M3 k := Matrix.diagonal ![1, 1, t]

private def switch2 (t : k) (D : M2 k) : M2 k :=
  !![D 0 0, t * D 0 1; t * D 1 0, D 1 1]

variable {t : k} {X Y : M3 k}

theorem sign3_sq (ht : t ^ 2 = 1) : sign3 t * sign3 t = 1 := by
  rw [sign3, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  apply congrArg Matrix.diagonal
  funext i
  fin_cases i <;> simp [← sq, ht]

theorem sign3_symm (ht : t ^ 2 = 1) (h : X * sign3 t = sign3 t * Y) :
    Y * sign3 t = sign3 t * X := by
  calc
    _ = sign3 t * (sign3 t * Y) * sign3 t := by
      rw [← Matrix.mul_assoc, sign3_sq ht, Matrix.one_mul]
    _ = _ := by rw [← h, Matrix.mul_assoc, Matrix.mul_assoc, sign3_sq ht, Matrix.mul_one]

theorem sign3_Q (ht : t ^ 2 = 1) (x : Vec k) : Q 1 ((sign3 t).mulVec x) = Q 1 x := by
  simp [Q, sign3, Matrix.mulVec_diagonal, mul_pow, ht]

theorem sign3_SO (ht : t ^ 2 = 1) (h : X * sign3 t = sign3 t * Y)
    (hX : X.det = 1 ∧ ∀ x, Q 1 (X.mulVec x) = Q 1 x) :
    Y.det = 1 ∧ ∀ x, Q 1 (Y.mulVec x) = Q 1 x := by
  constructor
  · have hn : (sign3 t).det ≠ 0 := by
      have hs := congrArg Matrix.det (sign3_sq ht)
      rw [Matrix.det_mul, Matrix.det_one] at hs
      exact left_ne_zero_of_mul_eq_one hs
    have hdet := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_mul, hX.1, one_mul] at hdet
    exact mul_left_cancel₀ hn (hdet.symm.trans (mul_one _).symm)
  · intro x
    have hh := hX.2 ((sign3 t).mulVec x)
    rw [Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec, sign3_Q ht, sign3_Q ht] at hh
    exact hh

private theorem switch2_det (ht : t ^ 2 = 1) (D : M2 k) : (switch2 t D).det = D.det := by
  simp [switch2, Matrix.det_fin_two]
  linear_combination (D 0 1 * D 1 0) * ht

private theorem switch2_point (ht : t ^ 2 = 1) (D : M2 k) (x y : Vec k)
    (h : D * ad 1 ((sign3 t).mulVec x) = ad 1 ((sign3 t).mulVec y) * D) :
    switch2 t D * ad 1 x = ad 1 y * switch2 t D := by
  have h₀₀ := congrArg (fun M : M2 k => M 0 0) h
  have h₀₁ := congrArg (fun M : M2 k => M 0 1) h
  have h₁₀ := congrArg (fun M : M2 k => M 1 0) h
  have h₁₁ := congrArg (fun M : M2 k => M 1 1) h
  simp [ad, sign3, Matrix.mulVec_diagonal, Matrix.mul_apply, Fin.sum_univ_two] at h₀₀ h₀₁ h₁₀ h₁₁
  ext i j
  fin_cases i <;> fin_cases j <;> simp [switch2, ad]
  · linear_combination t * h₀₀ + D 0 0 * (y 2 - x 2) * ht
  · linear_combination h₀₁
  · linear_combination h₁₀
  · linear_combination t * h₁₁ + D 1 1 * (x 2 - y 2) * ht

theorem value_switch (ht : t ^ 2 = 1) (h : X * sign3 t = sign3 t * Y)
    {ord : k → ℤ} {s c : ℂ} (hv : value 1 X ord s c) : value 1 Y ord s c := by
  obtain ⟨D, hn, he, hr⟩ := hv
  refine ⟨switch2 t D, by rw [switch2_det ht]; exact hn,
    by rw [switch2_det ht]; exact he, ?_⟩
  intro x
  apply switch2_point ht D x (Y.mulVec x)
  have hh := hr ((sign3 t).mulVec x)
  rw [Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec] at hh
  exact hh

end TJ.Spin
