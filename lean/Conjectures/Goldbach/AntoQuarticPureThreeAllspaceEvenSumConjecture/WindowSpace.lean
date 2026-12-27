import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.FieldSupply

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.SupplyLaw, revision 2e79e8c715 (Apache-2.0).

/-!
The two real factors and one complex factor are represented in four real
coordinates. Multiplication on the final plane is complex multiplication.
-/
open MeasureTheory Finset
open scoped Classical BigOperators
noncomputable section
namespace Quartic3.Semi

abbrev Space := Fin 4 → ℝ

def zi (x : Space) : ℂ := ⟨x 2, x 3⟩

@[simp] theorem zi_re (x : Space) : (zi x).re = x 2 := rfl
@[simp] theorem zi_im (x : Space) : (zi x).im = x 3 := rfl
@[simp] theorem zi_zero : zi 0 = 0 := rfl

def ziL : Space →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := zi
      map_add' := by intros; rfl
      map_smul' := by intros; apply Complex.ext <;> simp [Complex.smul_re,Complex.smul_im] }

@[simp] lemma ziL_apply (x : Space) : ziL x = zi x := rfl
@[simp] lemma zi_add (x y : Space) : zi (x+y) = zi x + zi y := rfl
@[simp] lemma zi_sub (x y : Space) : zi (x-y) = zi x - zi y := rfl
@[simp] lemma zi_smul (a : ℝ) (x : Space) : zi (a • x) = (a:ℂ) * zi x := by
  apply Complex.ext <;> simp

lemma zi_cont : Continuous zi := ziL.continuous

lemma plane_ext {x y : Space} (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) (h₂ : zi x = zi y) : x = y := by
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact congrArg Complex.re h₂
  · exact congrArg Complex.im h₂

def ident : Space := ![1,1,1,0]
def times (x y : Space) : Space :=
  ![x 0*y 0,x 1*y 1,(zi x * zi y).re,(zi x * zi y).im]

@[simp] lemma ident0 : ident 0 = 1 := rfl
@[simp] lemma ident1 : ident 1 = 1 := rfl
@[simp] lemma zi_ident : zi ident = 1 := rfl
@[simp] lemma times0 (x y : Space) : (times x y) 0 = x 0 * y 0 := rfl
@[simp] lemma times1 (x y : Space) : (times x y) 1 = x 1 * y 1 := rfl
@[simp] lemma zi_times (x y : Space) : zi (times x y) = zi x * zi y := rfl

@[simp] lemma ident_times (x : Space) : times ident x = x := by apply plane_ext <;> simp
@[simp] lemma times_ident (x : Space) : times x ident = x := by apply plane_ext <;> simp
lemma times_assoc (x y z : Space) : times (times x y) z = times x (times y z) := by
  apply plane_ext <;> simp [mul_assoc]
lemma times_comm (x y : Space) : times x y = times y x := by apply plane_ext <;> simp [mul_comm]

lemma times_smul (a b : ℝ) (x y : Space) :
    times (a • x) (b • y) = (a*b) • (times x y) := by
  apply plane_ext <;> simp <;> ring

lemma times_sub (x y z : Space) : times x (y-z) = times x y - times x z := by
  apply plane_ext <;> simp [mul_sub]

def multMap (x : Space) : Space →ₗ[ℝ] Space :=
  Matrix.toLin' !![x 0, 0, 0, 0; 0, x 1, 0, 0; 0, 0, x 2, -x 3; 0, 0, x 3, x 2]

@[simp] theorem multMap_apply (x y : Space) : multMap x y = times x y := by
  funext i
  fin_cases i <;>
    simp [multMap,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_four,times] <;> ring

def size (x : Space) : ℝ := |x 0| * |x 1| * ‖zi x‖^2
def solid (x : Space) : Prop := 0 < size x

lemma size_nonneg (x : Space) : 0 ≤ size x := by unfold size; positivity
lemma size_cont : Continuous size :=
  ((continuous_apply 0).abs.mul (continuous_apply 1).abs).mul (zi_cont.norm.pow 2)

lemma solid_iff (x : Space) : solid x ↔ x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ zi x ≠ 0 := by
  rw [solid, (size_nonneg x).lt_iff_ne, ne_comm]
  simp [size, and_assoc]

lemma solid_ident : solid ident := by simp [solid,size]
lemma size_times (x y : Space) : size (times x y) = size x * size y := by
  simp only [size,times0,times1,zi_times,norm_mul,abs_mul]
  ring

lemma solid_times {x y : Space} (hx : solid x) (hy : solid y) : solid (times x y) := by
  rw [solid,size_times]
  exact mul_pos hx hy

lemma size_smul {a : ℝ} (ha : 0 ≤ a) (x : Space) : size (a • x) = a^4 * size x := by
  simp only [size,zi_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Pi.smul_apply,smul_eq_mul,
    abs_mul,abs_of_nonneg ha]
  ring

set_option maxHeartbeats 800000 in
lemma det_multMap (x : Space) : |LinearMap.det (multMap x)| = size x := by
  have h : LinearMap.det (multMap x) = x 0*x 1*‖zi x‖^2 := by
    rw [multMap,LinearMap.det_toLin',Matrix.det_succ_row_zero,Fin.sum_univ_four,
      Complex.sq_norm,Complex.normSq_apply]
    simp only [Matrix.det_fin_three,Matrix.submatrix_apply,zi_re,zi_im]
    norm_num [Fin.succAbove, Fin.succ, Fin.castSucc]
    ring
  rw [h,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖zi x‖)]
  rfl

def mulEquiv {v : Space} (hv : solid v) : Space ≃L[ℝ] Space :=
  (LinearMap.equivOfIsUnitDet (f := multMap v) (isUnit_iff_ne_zero.mpr
    (abs_pos.mp ((det_multMap v).symm ▸ (show 0 < size v from hv))))).toContinuousLinearEquiv

@[simp] lemma mulEquiv_apply {v : Space} (hv : solid v) (y : Space) :
    mulEquiv hv y = times v y := by
  have h : IsUnit (LinearMap.det (multMap v)) := isUnit_iff_ne_zero.mpr
    (abs_pos.mp ((det_multMap v).symm ▸ (show 0 < size v from hv)))
  exact (LinearMap.equivOfIsUnitDet_apply h y).trans (multMap_apply _ _)

def emb (t : ℝ) (x : Quad) : Space :=
  ![ev t x, ev (-t) x, (complexPlace t x).re, (complexPlace t x).im]

@[simp] lemma emb0 (t : ℝ) (x : Quad) : emb t x 0 = ev t x := rfl
@[simp] lemma emb1 (t : ℝ) (x : Quad) : emb t x 1 = ev (-t) x := rfl
@[simp] lemma zi_emb (t : ℝ) (x : Quad) : zi (emb t x) = complexPlace t x := rfl

theorem emb_mul {t : ℝ} (ht : t^4 = 3) (x y : Quad) :
    emb t (prod x y) = times (emb t x) (emb t y) := by
  apply plane_ext
  · exact ev_mul ht _ _
  · exact ev_mul (by rw [Even.neg_pow (show Even 4 from ⟨2,rfl⟩),ht] : (-t)^4=3) _ _
  · exact complexPlace_mul ht _ _

theorem emb_sub (t : ℝ) (x y : Quad) : emb t (x-y) = emb t x - emb t y := by
  apply plane_ext <;> simp

theorem emb_add (t : ℝ) (x y : Quad) : emb t (x+y) = emb t x + emb t y := by
  apply plane_ext <;> simp

theorem mass_formula {t : ℝ} (ht : t^4 = 3) (v : Quad) : Supply.mass v = size (emb t v) := by
  simp only [Supply.mass,Supply.nval,Nat.cast_natAbs,Int.cast_abs,← places_prod ht,abs_mul,
    abs_of_nonneg (sq_nonneg ‖complexPlace t v‖),size,emb0,emb1,zi_emb]

def covol : ℝ := 24 * Real.sqrt 3

lemma covol_pos : 0 < covol := by unfold covol; positivity

def vol (Ω : Set Space) : ℝ := MeasureTheory.volume.real Ω / covol

def box (pos : Fin 4 → Prop) (a b : Space) : Set Space :=
  Set.pi Set.univ fun i => if pos i then Set.Ico (a i) (b i) else Set.Ioc (a i) (b i)
def points (t : ℝ) (Ω : Set Space) : Finset Quad :=
  if h : (emb t ⁻¹' Ω).Finite then h.toFinset else ∅

theorem mem_box {pos : Fin 4 → Prop} {a b x : Space} :
    x ∈ box pos a b ↔ ∀ i, if pos i then a i ≤ x i ∧ x i < b i else a i < x i ∧ x i ≤ b i := by
  rw [box, Set.mem_univ_pi]
  apply forall_congr'
  intro i
  split <;> rfl

theorem box_sub (pos : Fin 4 → Prop) (a b : Space) : box pos a b ⊆ Set.Icc a b := by
  intro x hx
  have h := mem_box.mp hx
  constructor
  · intro i
    specialize h i
    split at h
    · exact h.1
    · exact h.1.le
  · intro i
    specialize h i
    split at h
    · exact h.2.le
    · exact h.2

theorem box_bounded (pos : Fin 4 → Prop) (a b : Space) :
    Bornology.IsBounded (box pos a b) :=
  isCompact_Icc.isBounded.subset (box_sub _ _ _)


def matrix (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, t, t^2, t^3; 1, -t, t^2, -t^3; 1, 0, -t^2, 0; 0, t, 0, -t^3]

def realMap (t : ℝ) : Space →ₗ[ℝ] Space := Matrix.toLin' (matrix t)
def body (t : ℝ) : Set Space := realMap t '' Set.Icc (-1 : Space) 1

def coeff (x : Quad) : Space := ![(x.1 : ℝ), (x.2.1 : ℝ), (x.2.2.1 : ℝ), (x.2.2.2 : ℝ)]

theorem norm_coeff (x : Quad) : ‖coeff x‖ = ‖x‖ := by
  suffices h : ∀ c : ℝ, 0 ≤ c → (‖coeff x‖ ≤ c ↔ ‖x‖ ≤ c) from
    le_antisymm ((h _ (norm_nonneg _)).mpr le_rfl) ((h _ (norm_nonneg _)).mp le_rfl)
  intro c hc
  rw [pi_norm_le_iff_of_nonneg hc, Prod.norm_def, Prod.norm_def, Prod.norm_def]
  simp [coeff, Fin.forall_fin_succ, Int.norm_eq_abs]


theorem realMap_coeff (t : ℝ) (x : Quad) : realMap t (coeff x) = emb t x := by
  rcases x with ⟨a,b,c,d⟩
  funext i
  fin_cases i <;>
    simp [matrix, realMap, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      emb, ev,evalQ_def,complexPlace_re,complexPlace_im,coeff] <;> ring

set_option maxHeartbeats 1200000 in
theorem realMap_det {t : ℝ} (ht : t^4 = 3) : LinearMap.det (realMap t) = -covol := by
  have hs : Real.sqrt 3 = t^2 := by
    conv_lhs => rw [← ht,show (4:ℕ) = 2*2 by decide,pow_mul,Real.sqrt_sq (sq_nonneg t)]
  rw [covol,hs,realMap,LinearMap.det_toLin',Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply]
  norm_num [matrix, Fin.succAbove, Fin.succ, Fin.castSucc]
  linear_combination -8*t^2*ht

theorem realMap_bijective {t : ℝ} (ht : t^4 = 3) : Function.Bijective (realMap t) := by
  have h : IsUnit (LinearMap.det (realMap t)) := by
    rw [realMap_det ht,isUnit_iff_ne_zero,neg_ne_zero]; exact covol_pos.ne'
  have hb := (LinearMap.equivOfIsUnitDet h).bijective
  simpa only [show (LinearMap.equivOfIsUnitDet h : Space → Space) = realMap t from
    funext (LinearMap.equivOfIsUnitDet_apply h)] using hb

def equiv {t : ℝ} (ht : t^4 = 3) : Space ≃L[ℝ] Space :=
  (LinearEquiv.ofBijective (realMap t) (realMap_bijective ht)).toContinuousLinearEquiv

theorem equiv_apply {t : ℝ} (ht : t^4 = 3) (x : Space) :
    equiv ht x = realMap t x := rfl

theorem realMap_injective {t : ℝ} (ht : t^4 = 3) : Function.Injective (realMap t) :=
  (equiv ht).injective

theorem norm_le_emb {t : ℝ} (ht : t^4 = 3) (x : Quad) :
    ‖x‖ ≤ ‖(equiv ht).symm.toContinuousLinearMap‖ * ‖emb t x‖ := by
  have h := (equiv ht).symm.toContinuousLinearMap.le_opNorm (emb t x)
  change ‖(equiv ht).symm (emb t x)‖ ≤ _ at h
  rw [← realMap_coeff, ← equiv_apply ht, (equiv ht).symm_apply_apply, norm_coeff] at h
  rw [equiv_apply,realMap_coeff] at h
  exact h

theorem emb_le_norm {t : ℝ} (ht : t^4 = 3) (x : Quad) :
    ‖emb t x‖ ≤ ‖(equiv ht).toContinuousLinearMap‖ * ‖x‖ := by
  rw [← norm_coeff x, ← realMap_coeff]
  exact (equiv ht).toContinuousLinearMap.le_opNorm _

theorem mem_points {t : ℝ} {Ω : Set Space} {v : Quad}
    (ht : t^4 = 3) (hΩ : Bornology.IsBounded Ω) :
    v ∈ points t Ω ↔ emb t v ∈ Ω := by
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp hΩ
  have h : (emb t ⁻¹' Ω).Finite := by
    refine (Supply.box4 (‖(equiv ht).symm.toContinuousLinearMap‖ * C)).finite_toSet.subset ?_
    intro x hx
    exact Supply.box_mem.mpr ((norm_le_emb ht x).trans
      (mul_le_mul_of_nonneg_left (hC (emb t x) hx) (norm_nonneg _)))
  simp only [points, dite_eq_left h, Set.Finite.mem_toFinset, Set.mem_preimage]

theorem vol_image {t : ℝ} (ht : t^4 = 3) (s : Set Space) :
    vol (realMap t '' s) = volume.real s := by
  rw [vol,measureReal_def,Measure.addHaar_image_linearMap,realMap_det ht,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal', measureReal_def]

  rw [abs_neg,abs_of_pos covol_pos,max_eq_left covol_pos.le,mul_div_cancel_left₀ _ covol_pos.ne']

theorem volume_real_Icc (a b : Space) :
    volume.real (Set.Icc a b) = ∏ i, max (b i - a i) 0 := by
  rw [measureReal_def,Real.volume_Icc_pi,ENNReal.toReal_prod]
  simp only [ENNReal.toReal_ofReal']

theorem volume_real_box (pos : Fin 4 → Prop) (a b : Space) :
    volume.real (box pos a b) = ∏ i, max (b i - a i) 0 := by
  rw [measureReal_def,box,volume_pi_pi,ENNReal.toReal_prod]
  apply prod_congr rfl
  intro i _
  split
  · exact Real.volume_real_Ico
  · exact Real.volume_real_Ioc

theorem vol_body {t : ℝ} (ht : t^4 = 3) : vol (body t) = 16 := by
  rw [body,vol_image ht,volume_real_Icc]
  norm_num


end Quartic3.Semi
end
