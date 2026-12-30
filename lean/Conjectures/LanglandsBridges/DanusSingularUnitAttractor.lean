import Mathlib

theorem Conjectures.LanglandsBridges.DanusSingularUnitAttractor : (by
  classical
  exact
    ∀ (k : Type) [Field k] (t : kˣ) (M : Matrix (Fin 3) (Fin 3) k)
      (x y : Fin 25 → k),
      let d : Fin 3 → ℤ := ![1,1,-2]
      let N := fun i j => ((t^(d i+d j) : kˣ) : k) * M i j
      let Q := fun (a b : Fin 25 → k) (A : Matrix (Fin 3) (Fin 3) k) =>
        (∑ i, a i * b i) + A.det
      Q (t.val • x) ((↑(t⁻¹) : k) • y) N = Q x y M ∧
        (∀ A : Matrix (Fin 3) (Fin 3) k, (∀ i j, d i + d j < 0 → A i j = 0) →
          Q x 0 A = 0)) := by
  classical
  intro k _ t M x y
  let d : Fin 3 → ℤ := ![1,1,-2]
  let N : Matrix (Fin 3) (Fin 3) k :=
    fun i j => ((t ^ (d i + d j) : kˣ) : k) * M i j
  let Q : (Fin 25 → k) → (Fin 25 → k) → Matrix (Fin 3) (Fin 3) k → k :=
    fun a b A => (∑ i, a i * b i) + A.det
  change Q (t.val • x) ((↑(t⁻¹) : k) • y) N = Q x y M ∧
    (∀ A : Matrix (Fin 3) (Fin 3) k, (∀ i j, d i + d j < 0 → A i j = 0) →
      Q x 0 A = 0)
  constructor
  · let f : Fin 3 → k := fun i => ((t ^ d i : kˣ) : k)
    let D : Matrix (Fin 3) (Fin 3) k := Matrix.diagonal f
    have hN : N = D * M * D := by
      ext i j
      have hdiag_mul : (D * M) i j = f i * M i j :=
        Matrix.diagonal_mul f M i j
      have hmul_diag : (D * M * D) i j = (D * M) i j * f j :=
        Matrix.mul_diagonal f (D * M) i j
      have hDi : D i i = f i := Matrix.diagonal_apply_eq f i
      have hDj : D j j = f j := Matrix.diagonal_apply_eq f j
      calc
        N i j = ((t ^ (d i + d j) : kˣ) : k) * M i j := rfl
        _ = (((t ^ d i * t ^ d j : kˣ) : k) * M i j) := by
              rw [zpow_add]
        _ = ((((t ^ d i : kˣ) : k) * ((t ^ d j : kˣ) : k)) * M i j) := by
              rw [Units.val_mul]
        _ = (D i i * M i j) * D j j := by
              rw [hDi, hDj]
              ring
        _ = (D * M) i j * D j j := by
              rw [hdiag_mul, hDi]
        _ = (D * M * D) i j := by
              rw [hmul_diag, hDj]
    have hDdet : D.det = 1 := by
      simp only [D, Matrix.det_diagonal, Fin.prod_univ_three, f]
      simp [d, zpow_neg, zpow_ofNat]
      field_simp [Units.ne_zero t]
    have hdet : N.det = M.det := by
      rw [hN, Matrix.det_mul, Matrix.det_mul, hDdet]
      ring
    have hsum :
        (∑ i : Fin 25, (t.val • x) i * ((↑(t⁻¹) : k) • y) i) =
          ∑ i : Fin 25, x i * y i := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.smul_apply, smul_eq_mul]
      have htinv : (t : k) * ((t⁻¹ : kˣ) : k) = 1 := by
        simp
      calc
        ((t : k) * x i) * (((t⁻¹ : kˣ) : k) * y i)
            = ((t : k) * ((t⁻¹ : kˣ) : k)) * (x i * y i) := by
              ring
        _ = x i * y i := by
              rw [htinv, one_mul]
    change (∑ i : Fin 25, (t.val • x) i * ((↑(t⁻¹) : k) • y) i) + N.det =
      (∑ i : Fin 25, x i * y i) + M.det
    rw [hsum, hdet]
  · intro A hA
    change (∑ i : Fin 25, x i * (0 : Fin 25 → k) i) + A.det = 0
    have hrow : ∀ j : Fin 3, A 2 j = 0 := by
      intro j
      apply hA 2 j
      fin_cases j <;> norm_num [d]
    have hdet : A.det = 0 := Matrix.det_eq_zero_of_row_eq_zero 2 hrow
    simp [hdet]
