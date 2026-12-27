import Mathlib

-- SPDX-License-Identifier: Apache-2.0

/-!
# Multiplying two real coordinates and one complex coordinate

Keep the sup norm on the four real coordinates. The identity of this
multiplication has last coordinate zero. The complex coordinate contributes
twice to the real Jacobian.
-/
noncomputable section
open MeasureTheory
namespace Quartic7.Semi

abbrev Space := Fin 4 → ℝ

def pair (a b : ℝ) (z : ℂ) : Space := ![a,b,z.re,z.im]
def cx (x : Space) : ℂ := ⟨x 2, x 3⟩
def base : Space := pair 1 1 1
def cmul (x y : Space) : Space := pair (x 0 * y 0) (x 1 * y 1) (cx x * cx y)
def cinv (x : Space) : Space := pair (x 0)⁻¹ (x 1)⁻¹ (cx x)⁻¹
def expo (s : Space) : Space := pair (Real.exp (s 0)) (Real.exp (s 1)) (Complex.exp (cx s))
def chart (v s : Space) := cmul v (expo s)
def weight (x : Space) : ℝ := |x 0| * |x 1| * ‖cx x‖ ^ 2
def rate (s : Space) := s 0 + s 1 + 2*s 2
def solid (x : Space) : Prop := x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ cx x ≠ 0

variable {x y v w s u : Space}

@[simp] lemma pair_zero (a b : ℝ) (z : ℂ) : pair a b z 0 = a := rfl
@[simp] lemma pair_one (a b : ℝ) (z : ℂ) : pair a b z 1 = b := rfl
@[simp] lemma pair_two (a b : ℝ) (z : ℂ) : pair a b z 2 = z.re := rfl
@[simp] lemma pair_three (a b : ℝ) (z : ℂ) : pair a b z 3 = z.im := rfl
@[simp] lemma cx_pair (a b : ℝ) (z : ℂ) : cx (pair a b z) = z := rfl
@[simp] lemma cx_add (x y : Space) : cx (x + y) = cx x + cx y := rfl
@[simp] lemma cx_sub (x y : Space) : cx (x - y) = cx x - cx y := rfl
@[simp] lemma cx_zero : cx 0 = 0 := rfl
@[simp] lemma cx_re (x : Space) : (cx x).re = x 2 := rfl
@[simp] lemma cx_im (x : Space) : (cx x).im = x 3 := rfl
@[simp] lemma cx_smul (c : ℝ) (x : Space) : cx (c • x) = c • cx x := by apply Complex.ext <;> simp

theorem space_ext (h : x 0 = y 0) (k : x 1 = y 1) (g : cx x = cx y) : x = y := by
  ext i
  fin_cases i
  · exact h
  · exact k
  · exact congrArg Complex.re g
  · exact congrArg Complex.im g

@[simp] lemma cmul_zero (x y : Space) : cmul x y 0 = x 0 * y 0 := rfl
@[simp] lemma cmul_one (x y : Space) : cmul x y 1 = x 1 * y 1 := rfl
@[simp] lemma cx_cmul (x y : Space) : cx (cmul x y) = cx x * cx y := rfl
@[simp] lemma base_zero : base 0 = 1 := rfl
@[simp] lemma base_one : base 1 = 1 := rfl
@[simp] lemma cx_base : cx base = 1 := rfl
@[simp] lemma base_cmul (x : Space) : cmul base x = x := by apply space_ext <;> simp
@[simp] lemma cmul_base (x : Space) : cmul x base = x := by apply space_ext <;> simp

lemma cmul_comm (x y : Space) : cmul x y = cmul y x := by
  apply space_ext <;> simp [mul_comm]
lemma cmul_assoc (x y z : Space) : cmul (cmul x y) z = cmul x (cmul y z) := by
  apply space_ext <;> simp [mul_assoc]
lemma cmul_sub (x y z : Space) : cmul x (y-z) = cmul x y - cmul x z := by
  apply space_ext <;> simp [mul_sub]
lemma cmul_smul (x y : Space) (c : ℝ) : cmul x (c • y) = c • cmul x y := by
  apply space_ext <;> simp <;> ring
lemma smul_cmul (x y : Space) (c : ℝ) : cmul (c • x) y = c • cmul x y := by
  rw [cmul_comm,cmul_smul,cmul_comm]
lemma cmul_cinv (h : solid x) : cmul x (cinv x) = base := by
  apply space_ext <;> simp [cinv,h.1,h.2.1,h.2.2]
lemma cinv_cmul (h : solid x) : cmul (cinv x) x = base := by
  rw [cmul_comm,cmul_cinv h]
lemma cmul_cancel (h : solid x) (e : cmul x v = cmul x w) : v = w := by
  simpa only [← cmul_assoc,cinv_cmul h,base_cmul] using congrArg (cmul (cinv x)) e

lemma solid_base : solid base := by simp [solid]
lemma solid_mul (hv : solid v) (hw : solid w) : solid (cmul v w) :=
  ⟨mul_ne_zero hv.1 hw.1,mul_ne_zero hv.2.1 hw.2.1,mul_ne_zero hv.2.2 hw.2.2⟩
lemma weight_pos (h : solid x) : 0 < weight x :=
  mul_pos (mul_pos (abs_pos.mpr h.1) (abs_pos.mpr h.2.1))
    (sq_pos_of_pos (norm_pos_iff.mpr h.2.2))
lemma weight_nonneg (x : Space) : 0 ≤ weight x := by unfold weight; positivity
lemma weight_mul (x y : Space) : weight (cmul x y) = weight x * weight y := by
  simp only [weight,cmul_zero,cmul_one,cx_cmul,abs_mul,norm_mul]
  ring
@[simp] lemma weight_base : weight base = 1 := by simp [weight]

@[simp] lemma expo_fst (s : Space) : expo s 0 = Real.exp (s 0) := rfl
@[simp] lemma expo_snd (s : Space) : expo s 1 = Real.exp (s 1) := rfl
@[simp] lemma cx_expo (s : Space) : cx (expo s) = Complex.exp (cx s) := rfl
@[simp] lemma expo_zero : expo 0 = base := by
  apply space_ext <;> simp
lemma expo_add (s u : Space) : expo (s+u) = cmul (expo s) (expo u) := by
  apply space_ext <;> simp [Real.exp_add,Complex.exp_add]
lemma solid_expo (s : Space) : solid (expo s) :=
  ⟨(Real.exp_pos _).ne',(Real.exp_pos _).ne',Complex.exp_ne_zero _⟩
lemma weight_expo (s : Space) : weight (expo s) = Real.exp (rate s) := by
  simp only [weight,rate,expo_fst,expo_snd,abs_of_pos (Real.exp_pos _),cx_expo,
    Complex.norm_exp,cx_re,Real.exp_add, two_mul, sq]
@[simp] lemma chart_zero (v : Space) : chart v 0 = v := by simp [chart]
@[simp] lemma chart_base (s : Space) : chart base s = expo s := by simp [chart]
lemma chart_add (v s u : Space) : chart v (s+u) = chart (chart v s) u := by
  simp [chart,expo_add,cmul_assoc]
lemma chart_mul (v w s u : Space) :
    cmul (chart v s) (chart w u) = chart (cmul v w) (s+u) := by
  simp only [chart,expo_add,cmul_assoc]
  rw [← cmul_assoc (expo s),cmul_comm (expo s),cmul_assoc]
lemma solid_chart (hv : solid v) (s : Space) : solid (chart v s) :=
  solid_mul hv (solid_expo s)
lemma weight_chart (v s : Space) : weight (chart v s) = weight v * Real.exp (rate s) := by
  rw [chart,weight_mul,weight_expo]

def principal (s : Space) := s 3 ∈ Set.Ioc (-Real.pi) Real.pi
lemma expo_inj (hs : principal s) (hu : principal u) (e : expo s = expo u) : s = u := by
  apply space_ext
  · exact Real.exp_injective (congrFun e 0)
  · exact Real.exp_injective (congrFun e 1)
  · exact Complex.exp_inj_of_neg_pi_lt_of_le_pi hs.1 hs.2 hu.1 hu.2 (congrArg cx e)
lemma chart_inj (hv : solid v) (hs : principal s) (hu : principal u)
    (e : chart v s = chart v u) : s = u :=
  expo_inj hs hu (cmul_cancel hv e)

def cxCLM : Space →L[ℝ] ℂ := LinearMap.toContinuousLinearMap {
  toFun := cx
  map_add' := cx_add
  map_smul' := fun r x => cx_smul r x }
@[simp] lemma cxCLM_apply (s : Space) : cxCLM s = cx s := rfl

def cmulL (x : Space) : Space →ₗ[ℝ] Space where
  toFun := cmul x
  map_add' y z := by apply space_ext <;> simp [mul_add]
  map_smul' c y := cmul_smul x y c
def cmulCLM (x : Space) := (cmulL x).toContinuousLinearMap
@[simp] lemma cmulL_apply (x y : Space) : cmulL x y = cmul x y := rfl
@[simp] lemma cmulCLM_apply (x y : Space) : cmulCLM x y = cmul x y := rfl

def cmatrix (v : Space) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![v 0,0,0,0; 0,v 1,0,0; 0,0,v 2,-v 3; 0,0,v 3,v 2]
lemma cmulL_mat (v : Space) : cmulL v = Matrix.toLin' (cmatrix v) := by
  ext x i
  fin_cases i <;> simp [Matrix.toLin'_apply, cmatrix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, cmul,pair,cx] <;> ring

lemma det_cmul (v : Space) : |(cmulCLM v).det| = weight v := by
  change |LinearMap.det (cmulL v)| = _
  rw [cmulL_mat, LinearMap.det_toLin', Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply]
  norm_num [cmatrix, Fin.succAbove, Fin.succ, Fin.castSucc]
  rw [weight,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,cx_re,cx_im]
  rw [show v 1 * v 2 * v 2 + v 1 * v 3 * v 3 = v 1 * (v 2 * v 2 + v 3 * v 3) by ring, abs_mul,abs_of_nonneg (by nlinarith : 0 ≤ v 2 * v 2 + v 3 * v 3)]
  ring

end Quartic7.Semi
