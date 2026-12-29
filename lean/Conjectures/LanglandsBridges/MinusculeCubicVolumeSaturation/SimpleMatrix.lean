import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Common
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.SimpleWeight

noncomputable section
open scoped Classical Matrix
namespace MCV
namespace Geo

theorem op_condition (i : J) {s : ℤ} (hs : s = 1 ∨ s = -1) (r t : I) :
    (∀ j, wt r j = wt t j + s * Ctn i j) ↔ wt t i = -s ∧ refl i t = r := by
  constructor
  · intro h
    have hi := h i
    rw [show Ctn i i = 2 by simp [Ctn]] at hi
    have ht : wt t i = -s := by
      have hr := wt_cases r i
      have ht := wt_cases t i
      omega
    refine ⟨ht, wt_injective ?_⟩
    funext j
    rw [refl_wt, ht, h j, neg_mul, sub_neg_eq_add]
  · rintro ⟨ht, rfl⟩ j
    rw [refl_wt, ht, neg_mul, sub_neg_eq_add]

section
variable (K : Type) [CommRing K]

theorem op_apply (i : J) {s : ℤ} (hs : s = 1 ∨ s = -1) (r t : I) :
    op K wt i s r t = if wt t i = -s ∧ refl i t = r then 1 else 0 := by
  simp only [op, Matrix.of_apply, op_condition i hs]

theorem op_ne_zero_iff [Nontrivial K] (i : J) {s : ℤ} (hs : s = 1 ∨ s = -1) (r t : I) :
    op K wt i s r t ≠ 0 ↔ wt t i = -s ∧ refl i t = r := by
  rw [op_apply K i hs]
  simp

theorem op_transpose_of (w : Weights) (i : J) (s : ℤ) :
    (op K w i s)ᵀ = op K w i (-s) := by
  ext r t
  have h : (∀ j, w t j = w r j + s * Ctn i j) ↔
      (∀ j, w r j = w t j + -s * Ctn i j) := by
    constructor <;> intro h j <;> specialize h j <;> simp only [neg_mul] at * <;> omega
  simp only [op, Matrix.transpose_apply, Matrix.of_apply, h]

theorem op_transpose (i : J) (s : ℤ) : (op K wt i s)ᵀ = op K wt i (-s) :=
  op_transpose_of K wt i s

theorem op_apply_row (i : J) {s : ℤ} (hs : s = 1 ∨ s = -1) (r t : I) :
    op K wt i s r t = if wt r i = s ∧ refl i r = t then 1 else 0 := by
  have hn : -s = 1 ∨ -s = -1 := by omega
  change (op K wt i s)ᵀ t r = _
  rw [op_transpose, op_apply K i hn, neg_neg]

private theorem op_project (i : J) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ d : Mat K, d * op K wt i s = op K wt i s ∧ op K wt i s * d = 0 := by
  refine ⟨Matrix.diagonal (fun t => if wt t i = s then 1 else 0), ?_, ?_⟩
  · ext r t
    rw [Matrix.diagonal_mul, op_apply_row K i hs]
    by_cases h : wt r i = s <;> simp [h]
  · ext r t
    rw [Matrix.mul_diagonal, op_apply K i hs, Matrix.zero_apply]
    by_cases h : wt t i = s
    · have hn : wt t i ≠ -s := by omega
      simp [hn]
    · simp [h]

theorem op_mul_self (i : J) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    op K wt i s * op K wt i s = 0 := by
  obtain ⟨d, h₁, h₂⟩ := op_project K i hs
  calc
    _ = op K wt i s * (d * op K wt i s) := by rw [h₁]
    _ = 0 := by rw [← mul_assoc, h₂, zero_mul]

theorem op_sq (i : J) {s : ℤ} (hs : s = 1 ∨ s = -1) : op K wt i s ^ 2 = 0 := by
  rw [sq, op_mul_self K i hs]

theorem op_e (i : J) {s : ℤ} (hs : s = 1 ∨ s = -1) (t : I) :
    op K wt i s *ᵥ e K t = if wt t i = -s then e K (refl i t) else 0 := by
  rw [e, Matrix.mulVec_single_one]
  funext r
  change op K wt i s r t = _
  rw [op_apply K i hs]
  by_cases h : wt t i = -s <;> simp [e, Pi.single_apply, h, eq_comm]

end

variable {K : Type} [CommRing K]

theorem rootMat_mul (i : J) {s : ℤ} (hs : s = 1 ∨ s = -1) (z u : K) :
    (1 + z • op K wt i s) * (1 + u • op K wt i s) = 1 + (z + u) • op K wt i s := by
  rw [add_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    op_mul_self K i hs, smul_zero, smul_zero, add_zero, add_smul, add_assoc, add_comm (u • _)]

theorem rootMat_inverse (i : J) {s : ℤ} (hs : s = 1 ∨ s = -1) (z : K) :
    (1 + z • op K wt i s) * (1 + (-z) • op K wt i s) = 1 := by
  rw [rootMat_mul i hs, add_neg_cancel, zero_smul, add_zero]

theorem rootMat_inv (i : J) {s : ℤ} (hs : s = 1 ∨ s = -1) (z : K) :
    (1 + z • op K wt i s)⁻¹ = 1 + (-z) • op K wt i s :=
  Matrix.inv_eq_right_inv (rootMat_inverse i hs z)

theorem rootMat_det (i : J) {s : ℤ} (hs : s = 1 ∨ s = -1) (z : K) :
    (1 + z • op K wt i s).det = 1 := by
  obtain ⟨d, h₁, h₂⟩ := op_project K i hs
  have hd := Matrix.det_one_add_mul_comm d (z • op K wt i s)
  rw [Matrix.mul_smul, h₁, Matrix.smul_mul, h₂, smul_zero, add_zero, Matrix.det_one] at hd
  exact hd

theorem rootMat_transpose (i : J) (s : ℤ) (z : K) :
    (1 + z • op K wt i s)ᵀ = 1 + z • op K wt i (-s) := by
  rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, op_transpose]

end Geo
end MCV
