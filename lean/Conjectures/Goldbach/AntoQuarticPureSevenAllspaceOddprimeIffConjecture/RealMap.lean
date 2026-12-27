import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.Regular
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.BasisGeometry

-- SPDX-License-Identifier: Apache-2.0
-- Adapted to a quartic field with two real places and a complex place,
-- from dhw1225's AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715),
-- under Apache-2.0, retaining the original module credits.

/-! # The covolume of the coefficient lattice and the semiprime window -/
noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace Quartic7.Semi

def emb (t : ℝ) (x : Quad) := pair (ev t x) (ev (-t) x) (complexPlace t x)
def points (t : ℝ) (Ω : Set Space) : Finset Quad :=
  if h : (emb t ⁻¹' Ω).Finite then h.toFinset else ∅

@[simp] theorem emb_fst (t : ℝ) (x : Quad) : emb t x 0 = ev t x := rfl
@[simp] theorem emb_snd (t : ℝ) (x : Quad) : emb t x 1 = ev (-t) x := rfl
@[simp] theorem cx_emb (t : ℝ) (x : Quad) : cx (emb t x) = complexPlace t x := rfl

theorem emb_mul {t : ℝ} (ht : t^4 = 7) (x y : Quad) :
    emb t (prod x y) = cmul (emb t x) (emb t y) := by
  exact space_ext (places_mul ht 0 x y) (places_mul ht 1 x y) (complexPlace_mul ht x y)

theorem emb_sub (t : ℝ) (x y : Quad) : emb t (x-y) = emb t x - emb t y := by
  apply space_ext <;> simp

theorem weight_emb {t : ℝ} (ht : t^4 = 7) (x : Quad) :
    weight (emb t x) = Supply.mass x := by
  rw [weight,emb_fst,emb_snd,cx_emb,← abs_mul,
    ← abs_of_nonneg (sq_nonneg ‖complexPlace t x‖),← abs_mul,places_prod ht]
  simp [Supply.mass,Supply.nval]

def matrix (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,t,t^2,t^3;1,-t,t^2,-t^3;1,0,-t^2,0;0,t,0,-t^3]

def realMap (t : ℝ) : Space →ₗ[ℝ] Space := Matrix.toLin' (matrix t)
def body (t : ℝ) : Set Space := realMap t '' Set.Icc (-1 : Space) 1

structure GoodWindow (t d : ℝ) (Ω : Set Space) : Prop where
  hd : 0 < d
  hd1 : d < 1
  bounded : Bornology.IsBounded Ω
  frontier_null : volume (frontier Ω) = 0
  away : ∀ x ∈ closure Ω, solid x
  volume_pos : 0 < vol Ω
  inside : ∀ x ∈ cube d, ∀ y ∈ Ω, cmul x y ∈ body t

def coeff (x : Quad) : Space := ![(x.1 : ℝ), (x.2.1 : ℝ), (x.2.2.1 : ℝ), (x.2.2.2 : ℝ)]

theorem norm_coeff (x : Quad) : ‖coeff x‖ = ‖x‖ := by
  suffices h : ∀ c : ℝ, 0 ≤ c → (‖coeff x‖ ≤ c ↔ ‖x‖ ≤ c) from
    le_antisymm ((h _ (norm_nonneg _)).mpr le_rfl) ((h _ (norm_nonneg _)).mp le_rfl)
  intro c hc
  rw [pi_norm_le_iff_of_nonneg hc, Supply.height_iff]
  simp [coeff, Fin.forall_fin_succ]

theorem realMap_coeff (t : ℝ) (x : Quad) : realMap t (coeff x) = emb t x := by
  rcases x with ⟨a,b,c,d⟩
  ext i
  fin_cases i <;>
    simp [matrix, realMap, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      emb,pair,ev,evalQ_def,complexPlace_re,complexPlace_im,coeff] <;> ring

theorem realMap_det {t : ℝ} (ht : t^4 = 7) : LinearMap.det (realMap t) = -covol := by
  have hs : Real.sqrt 7 = t^2 := by
    rw [← ht,show t^4 = (t^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
  rw [realMap, LinearMap.det_toLin', Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply]
  norm_num [matrix, Fin.succAbove, Fin.succ, Fin.castSucc]
  rw [covol,hs]
  linear_combination -8*t^2*ht

theorem realMap_bijective {t : ℝ} (ht : t^4 = 7) : Function.Bijective (realMap t) := by
  have h : IsUnit (LinearMap.det (realMap t)) := by
    rw [realMap_det ht,isUnit_iff_ne_zero,neg_ne_zero]
    exact covol_pos.ne'
  have hb := (LinearMap.equivOfIsUnitDet h).bijective
  simpa only [show (LinearMap.equivOfIsUnitDet h : Space → Space) = realMap t from
    funext (LinearMap.equivOfIsUnitDet_apply h)] using hb

def equiv {t : ℝ} (ht : t^4 = 7) : Space ≃L[ℝ] Space :=
  (LinearEquiv.ofBijective (realMap t) (realMap_bijective ht)).toContinuousLinearEquiv

theorem equiv_apply {t : ℝ} (ht : t^4 = 7) (x : Space) :
    equiv ht x = realMap t x := rfl

theorem realMap_injective {t : ℝ} (ht : t^4 = 7) : Function.Injective (realMap t) :=
  (equiv ht).injective

theorem norm_le_emb {t : ℝ} (ht : t^4 = 7) (x : Quad) :
    ‖x‖ ≤ ‖(equiv ht).symm.toContinuousLinearMap‖ * ‖emb t x‖ := by
  have h := (equiv ht).symm.toContinuousLinearMap.le_opNorm (emb t x)
  change ‖(equiv ht).symm (emb t x)‖ ≤ _ at h
  rw [← realMap_coeff, ← equiv_apply ht, (equiv ht).symm_apply_apply, norm_coeff] at h
  rw [equiv_apply,realMap_coeff] at h
  exact h

theorem emb_le_norm {t : ℝ} (ht : t^4 = 7) (x : Quad) :
    ‖emb t x‖ ≤ ‖(equiv ht).toContinuousLinearMap‖ * ‖x‖ := by
  rw [← norm_coeff x, ← realMap_coeff]
  exact (equiv ht).toContinuousLinearMap.le_opNorm _

theorem mem_points {t : ℝ} {Ω : Set Space} {v : Quad}
    (ht : t^4 = 7) (hΩ : Bornology.IsBounded Ω) :
    v ∈ points t Ω ↔ emb t v ∈ Ω := by
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp hΩ
  have h : (emb t ⁻¹' Ω).Finite := by
    refine (Supply.box4 (‖(equiv ht).symm.toContinuousLinearMap‖ * C)).finite_toSet.subset ?_
    intro x hx
    exact Supply.box_mem.mpr ((norm_le_emb ht x).trans
      (mul_le_mul_of_nonneg_left (hC (emb t x) hx) (norm_nonneg _)))
  simp only [points, dite_eq_left h, Set.Finite.mem_toFinset, Set.mem_preimage]


theorem vol_image {t : ℝ} (ht : t^4 = 7) (s : Set Space) :
    vol (realMap t '' s) = volume.real s := by
  rw [vol,measureReal_def,Measure.addHaar_image_linearMap,realMap_det ht,
    ENNReal.toReal_mul, abs_neg,abs_of_pos covol_pos, ENNReal.toReal_ofReal covol_pos.le,
    measureReal_def]
  field_simp [covol_pos.ne']

theorem volume_real_Icc (a b : Space) :
    volume.real (Set.Icc a b) = ∏ i, max (b i - a i) 0 := by
  rw [measureReal_def,Real.volume_Icc_pi,ENNReal.toReal_prod]
  simp only [ENNReal.toReal_ofReal']

theorem vol_body {t : ℝ} (ht : t^4 = 7) : vol (body t) = 16 := by
  rw [body,vol_image ht,volume_real_Icc]
  norm_num


variable {t A : ℝ} {a : Quad}
theorem mem_body (ht : t^4 = 7) (hA : 0 < A) :
    A⁻¹ • emb t a ∈ body t ↔ ‖a‖ ≤ A := by
  have h : (A⁻¹ • coeff a ∈ Set.Icc (-1 : Space) 1) ↔ ‖A⁻¹ • coeff a‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    simp only [Set.mem_Icc,Pi.le_def,Pi.neg_apply, Pi.one_apply,Real.norm_eq_abs, abs_le]
    exact forall_and.symm
  rw [norm_smul_of_nonneg (inv_nonneg.mpr hA.le),norm_coeff,inv_mul_le_iff₀ hA,mul_one] at h
  rw [body, ← realMap_coeff, ← map_smul, ← h]
  constructor
  · rintro ⟨x,hx,he⟩
    rwa [← realMap_injective ht he]
  exact fun hv => ⟨_,hv,rfl⟩


end Quartic7.Semi
