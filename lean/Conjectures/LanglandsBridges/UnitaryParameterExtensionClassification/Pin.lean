import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Parameter

noncomputable section
open scoped Classical Matrix
namespace UPEC

variable {k : Type} [Field k] {n : ℕ}

theorem eps_sq (k : Type) [Field k] (n : ℕ) : eps k n * eps k n = 1 := by
  unfold eps
  rw [← mul_pow, neg_mul_neg, one_mul, one_pow]

theorem pin_transpose (k : Type) [Field k] (n : ℕ) :
    (pin k n)ᵀ = eps k n • pin k n := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [pin, Matrix.of_apply]
  by_cases h : i.val + j.val + 1 = n
  · rw [ite_eq_left (show j.val + i.val + 1 = n by omega), ite_eq_left h, eps,
      show n - 1 = j.val + i.val by omega, pow_add, mul_assoc, ← mul_pow, neg_mul_neg,
      one_mul, one_pow, mul_one]
  · rw [ite_eq_right (show j.val + i.val + 1 ≠ n by omega), ite_eq_right h, mul_zero]

private theorem pin_mul_transpose (k : Type) [Field k] (n : ℕ) :
    pin k n * (pin k n)ᵀ = 1 := by
  ext i j
  have hi : i.val + i.rev.val + 1 = n := by
    rw [Fin.val_rev]
    omega
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i.rev (Finset.mem_univ _)]
  · simp only [Matrix.transpose_apply, pin, Matrix.of_apply, Matrix.one_apply, ite_eq_left hi]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left hi, ite_eq_left rfl, ← mul_pow, neg_mul_neg, one_mul, one_pow]
    · rw [ite_eq_right (show j.val + i.rev.val + 1 ≠ n by omega), ite_eq_right h, mul_zero]
  · intro l _ hl
    have h : i.val + l.val + 1 ≠ n := by omega
    rw [pin, Matrix.of_apply, ite_eq_right h, zero_mul]

theorem pin_unit (k : Type) [Field k] (n : ℕ) : IsUnit (pin k n) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_right_inverse (pin_mul_transpose k n))

private theorem pin_det (k : Type) [Field k] (n : ℕ) : IsUnit (pin k n).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (pin_unit k n)

theorem pin_inv (k : Type) [Field k] (n : ℕ) : (pin k n)⁻¹ = (pin k n)ᵀ :=
  Matrix.inv_eq_right_inv (pin_mul_transpose k n)

private theorem pin_inv_transpose (k : Type) [Field k] (n : ℕ) :
    ((pin k n)⁻¹)ᵀ = eps k n • (pin k n)⁻¹ := by
  rw [pin_inv, Matrix.transpose_transpose, pin_transpose, smul_smul, eps_sq, one_smul]

theorem theta_mul {A B : Mat k n} (_ha : IsUnit A) (_hb : IsUnit B) :
    theta (A * B) = theta A * theta B := by
  unfold theta
  rw [Matrix.mul_inv_rev, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ (pin_det k n)]

theorem form_unit {S : Mat k n} (hs : IsUnit S) : IsUnit (form S) :=
  Matrix.isUnit_nonsing_inv_iff.mpr (hs.mul (pin_unit k n))

private theorem form_mul_self {S : Mat k n} (hs : IsUnit S) :
    form S * S = (pin k n)⁻¹ := by
  rw [form, Matrix.mul_inv_rev, Matrix.nonsing_inv_mul_cancel_right _ _
    ((Matrix.isUnit_iff_isUnit_det _).mp hs)]

private theorem form_mul_theta {S : Mat k n} (hs : IsUnit S) (y : Mat k n) :
    form S * (S * theta y) = (y⁻¹)ᵀ * (pin k n)⁻¹ := by
  rw [← Matrix.mul_assoc, form_mul_self hs, theta, Matrix.mul_assoc (pin k n),
    Matrix.nonsing_inv_mul_cancel_left _ _ (pin_det k n)]

/- This identity compares two actions on possibly different arguments.
   The diagonal case describes isometries, and the twisted case describes invariance. -/
private theorem form_equiv_aux {x y S T : Mat k n} (hy : IsUnit y)
    (hs : IsUnit S) (ht : IsUnit T) :
    x * S = T * theta y ↔ yᵀ * form T * x = form S := by
  have hyt : IsUnit yᵀ := (Matrix.isUnit_transpose _).mpr hy
  have he : yᵀ * form T * (T * theta y) = (pin k n)⁻¹ := by
    rw [Matrix.mul_assoc, form_mul_theta ht, Matrix.transpose_nonsing_inv,
      Matrix.mul_nonsing_inv_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hyt)]
  calc
    _ ↔ yᵀ * form T * (x * S) = yᵀ * form T * (T * theta y) :=
      (hyt.mul (form_unit ht)).mul_right_inj.symm
    _ ↔ (yᵀ * form T * x) * S = form S * S := by
      rw [he, form_mul_self hs, Matrix.mul_assoc (yᵀ * form T)]
    _ ↔ _ := hs.mul_left_inj

theorem form_equiv {x S T : Mat k n} (hx : IsUnit x) (hs : IsUnit S) (ht : IsUnit T) :
    x * S = T * theta x ↔ xᵀ * form T * x = form S :=
  form_equiv_aux hx hs ht

private theorem form_transpose {S : Mat k n} (hs : IsUnit S) :
    (form S)ᵀ = eps k n • (form S * (S * theta S)) := by
  rw [form_mul_theta hs, form, Matrix.mul_inv_rev, Matrix.transpose_mul, pin_inv_transpose,
    Matrix.mul_smul]

private theorem square_equiv {S U : Mat k n} (hs : IsUnit S) :
    S * theta S = U ↔ (form S)ᵀ = eps k n • (form S * U) := by
  have he : eps k n ≠ 0 := left_ne_zero_of_mul_eq_one (eps_sq k n)
  rw [form_transpose hs]
  exact (form_unit hs).mul_right_inj.symm.trans (smul_right_injective _ he).eq_iff.symm

variable {Γ : Type} [Group Γ] {H : Subgroup Γ} {τ : H →* H} {u : H} {r : H →* Mat k n}

private theorem ext_iff_pair {S : Mat k n} (hs : IsUnit S) :
    ExtData τ u r S ↔ Pair τ u r (eps k n) (form S) := by
  have comm (h : H) : r (τ h) * S = S * theta (r h) ↔
      (r h)ᵀ * form S * r (τ h) = form S :=
    form_equiv_aux ((Group.isUnit h).map r) hs hs
  constructor
  · intro h
    exact ⟨form_unit hs, fun g => (comm g).mp (h.comm g), (square_equiv hs).mp h.sq⟩
  · intro h
    exact ⟨hs, fun g => (comm g).mpr (h.inv g), (square_equiv hs).mpr h.sym⟩

theorem ExtData.pair {S : Mat k n} (h : ExtData τ u r S) :
    Pair τ u r (eps k n) (form S) :=
  (ext_iff_pair h.unit).mp h

theorem ExtData.of_pair {B : Mat k n} (h : Pair τ u r (eps k n) B) :
    ExtData τ u r (B⁻¹ * (pin k n)⁻¹) := by
  have hs : IsUnit (B⁻¹ * (pin k n)⁻¹) :=
    (Matrix.isUnit_nonsing_inv_iff.mpr h.unit).mul
      (Matrix.isUnit_nonsing_inv_iff.mpr (pin_unit k n))
  apply (ext_iff_pair hs).mpr
  rw [form, Matrix.nonsing_inv_mul_cancel_right _ _ (pin_det k n),
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h.unit)]
  exact h

end UPEC
