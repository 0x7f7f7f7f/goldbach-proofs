import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.ScaleRaw

/-! Dividing each left hyperbolic coordinate by the last coefficient
scales the quadratic form and its polarization by the same scalar. -/

noncomputable section
namespace TJ.Raw
open LiuInert LiuInert.Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ} (R : Raw k G n)

def coeff : I n → k := Sum.elim (fun _ => R.d) (fun _ => 1)

lemma coeff_ne (i : I n) : R.coeff i ≠ 0 := by
  rcases i with i | i
  · exact R.hd
  · exact one_ne_zero

def Φ : Inert.P k n ≃ₗ[k] Inert.P k n where
  toFun x i := (R.coeff i)⁻¹ * x i
  invFun x i := R.coeff i * x i
  left_inv x := by funext i; exact mul_inv_cancel_left₀ (R.coeff_ne i) _
  right_inv x := by funext i; exact inv_mul_cancel_left₀ (R.coeff_ne i) _
  map_add' x y := by funext i; exact mul_add _ _ _
  map_smul' a x := by funext i; exact mul_left_comm _ _ _

lemma Φ_apply (x : Inert.P k n) (i : I n) : R.Φ x i = (R.coeff i)⁻¹ * x i := rfl
lemma Φ_symm (x : Inert.P k n) (i : I n) : R.Φ.symm x i = R.coeff i * x i := rfl

lemma Φ_e (x : Inert.P k n) (i : J n) : R.Φ x (e i) = R.d⁻¹ * x (e i) := rfl

lemma Φ_f (x : Inert.P k n) (i : J n) : R.Φ x (f i) = x (f i) := by
  change (1 : k)⁻¹ * x (f i) = _
  rw [inv_one, one_mul]

lemma Φ_o (x : Inert.P k n) : R.Φ x Inert.z = x Inert.z := by
  change (1 : k)⁻¹ * x Inert.z = _
  rw [inv_one, one_mul]

lemma Φ_zero (x : Inert.P k n) (i : I n) : R.Φ x i = 0 ↔ x i = 0 := by
  rw [R.Φ_apply, mul_eq_zero, or_iff_right (inv_ne_zero (R.coeff_ne i))]

lemma Φ_quad (x : Inert.P k n) : R.d * Inert.Q (R.Φ x) = R.Q x := by
  rw [Inert.Q, mul_add, Finset.mul_sum, R.Φ_o]
  unfold Q Input.quad
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [R.Φ_e, R.Φ_f, ← mul_assoc, mul_inv_cancel_left₀ R.hd]

lemma Φ_pol (x y : Inert.P k n) :
    R.d * pol (R.Φ x) (R.Φ y) = Input.polar R.d x y := by
  rw [pol, ← map_add, mul_sub, mul_sub, R.Φ_quad, R.Φ_quad, R.Φ_quad]
  rfl

lemma Φ_mid (x : Inert.P k n) : mid (R.Φ x) = R.Φ (mid x) := by
  funext i
  simp only [mid, R.Φ_apply, mul_ite, mul_zero]

lemma Φ_pick (x : Inert.P k n) : R.pick (R.Φ x) ↔ R.pick x := by
  unfold pick Input.picked
  simp only [R.Φ_zero]

def L₁ : Inert.P k n →ₗ[k] k := R.L.comp R.Φ.symm.toLinearMap

lemma L₁_Φ (x : Inert.P k n) : R.L₁ (R.Φ x) = R.L x := by
  change R.L (R.Φ.symm (R.Φ x)) = _
  rw [LinearEquiv.symm_apply_apply]

lemma Φ_Z (x : Inert.P k n) : R.Φ x ∈ Z R.L₁ ↔ x ∈ Input.cut R.L := by
  change mid (R.Φ x) = R.Φ x ∧ R.L₁ (R.Φ x) = 0 ↔ _
  rw [R.Φ_mid, R.Φ.injective.eq_iff, IW.mid_eq, R.L₁_Φ]
  rfl

end TJ.Raw
