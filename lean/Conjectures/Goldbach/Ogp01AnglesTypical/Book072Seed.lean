import Conjectures.Goldbach.Ogp01AnglesTypical.Book022Rankin
import Conjectures.Goldbach.Ogp01AnglesTypical.Book065OffDiagonal
import Conjectures.Goldbach.Ogp01AnglesTypical.Book070TransformR
import Conjectures.Goldbach.Ogp01AnglesTypical.Book071Assembly
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Seed.Combine
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectrum (Extension Frequency full)
open Barnes (Region Initial)
open Weyl (E E_norm)
open Fold (tower tower_one tower_pos)
open scoped UpperHalfPlane FourierTransform
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {σ X Y R D C S T y : ℝ} {ℓ : ℤ} {τ : ℍ}
variable {F : ℝ → ℤ → ℂ → ℂ} {B : ℝ → ℝ}
open scoped MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices DRMeasure
open DM (matrix SL Label lift)
open Unary (splitInt split_cast split_apply split_tsum)
open Fold (pos Period values sieve restricted)
variable {W : ℍ → ℂ} {Z : ℂ} {G : SL}
open Trace (ray rate ray_ne ray_neg sheet character ee)
open Fold (point)
variable {g : ℕ → ℂ} {n : ℤ} {a : ZMod q} {v t : ℝ}
open Weyl (fade fade_nn fade_sum Controlled controlled)
variable {A : ℕ → ℂ → ℂ}
variable {D : ℝ → ℝ} {U : ℂ → ℍ → ℂ}
def other (h : ℕ) (F : ℝ → ℤ → ℂ → ℂ) (s : ℂ) (τ : ℍ) :=
  (-1:ℂ)^h * lineFactor s τ.im * τ.im * series F s τ.im τ.re
lemma line_norm (hs : Region s) (hy : 0 < y) :
    ‖lineFactor s y‖ ≤ tower y ^ 3 := by
  rw [lineFactor,norm_exp,mul_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  rcases le_total 1 y with h|h
  · apply le_trans _ (one_le_pow₀ (tower_one hy))
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (by linarith [hs.1]) (Real.log_nonneg h))
  apply le_trans _ (pow_le_pow_left₀ (by positivity) (tower_inv hy) 3)
  rw [inv_pow,← Real.exp_log hy,Real.log_exp,← Real.exp_nat_mul,← Real.exp_neg,Real.exp_le_exp]
  push_cast
  nlinarith [Real.log_nonpos hy.le h,hs.2]
lemma other_bound (hf : Coefficients h j B F) (hs : Region s) (hr : ‖s‖ ≤ S) (τ : ℍ) :
    ‖other h F s τ‖ ≤ (B S * ∑' ℓ, waveMass ℓ) * tower τ.im^(j+4) := by
  have hw : 0 ≤ ∑' ℓ, waveMass ℓ := tsum_nonneg waveMass_nonneg
  have ht := (tower_pos τ.im_pos).le
  have hb := hf.nn S
  rw [other,norm_mul,norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    norm_real,Real.norm_of_nonneg τ.im_pos.le]
  refine (mul_le_mul (mul_le_mul (line_norm hs τ.im_pos) (tower_y τ.im_pos)
    τ.im_pos.le (by positivity)) (hf.series_bound hs hr τ.im_pos τ.re) (norm_nonneg _)
    (by positivity)).trans_eq ?_
  rw [pow_add];ring
structure SmoothSeed (h : ℕ) (U : ℂ → ℍ → ℂ) : Prop where
  meas : ∀ {s}, Region s → Measurable (U s)
  diff : ∀ {s}, Region s → ∀ τ : ℍ, DifferentiableAt ℂ (fun w => U w τ) s
  bound : ∀ S : ℝ, ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ (s : ℂ), Region s → ‖s‖ ≤ S →
    ∀ τ : ℍ, ‖U s τ‖ ≤ C * tower τ.im^k
  agree : ∀ {N : ℕ} {g : ℕ → ℂ}, OGP.Form N (2*h) 1 g → N ∣ base^2 →
    ∀ {σ : ℝ}, Initial σ → ∀ {τ : ℍ}, Summable (values (weight h g σ) τ) →
      Fold.restricted (base^2) (weight h g σ) τ = pair h g τ * U σ τ
lemma make_seed (ha : Columns D A) (hf : Coefficients h j B F) :
    SmoothSeed h (fun s τ => unitRow A h s τ + other h F s τ) := by
  constructor
  · intro s hs
    refine (unit_meas ..).add (Measurable.mul ?_ (series_meas hf hs))
    unfold lineFactor
    fun_prop
  · intro s hs τ
    apply (ha.unit_diff h hs τ).add
    unfold other
    refine DifferentiableAt.mul ?_ (hf.series_diff hs τ.im_pos τ.re)
    unfold lineFactor
    fun_prop
  · intro S
    let X := cushion D S h * ∑' m, squareInv m
    let Y := B S * ∑' ℓ, waveMass ℓ
    have hx : 0 ≤ X := mul_nonneg (mul_nonneg (ha.nn _) (Nat.cast_nonneg _))
      (tsum_nonneg fun m => by unfold squareInv;positivity)
    have hy : 0 ≤ Y := mul_nonneg (hf.nn _) (tsum_nonneg waveMass_nonneg)
    refine ⟨X+Y,j+11,add_nonneg hx hy,fun s hs hr τ => ?_⟩
    rw [add_mul]
    apply (norm_add_le ..).trans
    exact add_le_add ((ha.unit_bound h hs hr τ).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (tower_one τ.im_pos) (by omega)) hx))
      ((other_bound hf hs hr τ).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (tower_one τ.im_pos) (by omega)) hy))
  · intro N g hg hn σ hi τ hs
    rw [evaluate hg hn hf hi hs,ha.unit_eq _ (by rw [ofReal_re];exact hi.1.le)]
    rfl
theorem smooth_seed (hh : 0 < h) (hk : data.k = 2*h) : ∃ U, SmoothSeed h U := by
  obtain ⟨j,B,F,hf⟩ := exists_coefficients hh hk
  obtain ⟨D,A,ha⟩ := exists_columns (Δ₀:=Δ₀)
  exact ⟨_,make_seed ha hf⟩
end GLPrime.Eisen.Higher.Synthesis
end
end

-- Seed.Integrate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectrum (Extension Frequency full)
open Barnes (Region Initial)
open Weyl (E E_norm)
open Fold (tower tower_one tower_pos)
open scoped UpperHalfPlane FourierTransform
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {σ X Y R D C S T y : ℝ} {ℓ : ℤ} {τ : ℍ}
variable {F : ℝ → ℤ → ℂ → ℂ} {B : ℝ → ℝ}
open scoped MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices DRMeasure
open DM (matrix SL Label lift)
open Unary (splitInt split_cast split_apply split_tsum)
open Fold (pos Period values sieve restricted)
variable {W : ℍ → ℂ} {Z : ℂ} {G : SL}
open Trace (ray rate ray_ne ray_neg sheet character ee)
open Fold (point)
variable {g : ℕ → ℂ} {n : ℤ} {a : ZMod q} {v t : ℝ}
open Weyl (fade fade_nn fade_sum Controlled controlled)
variable {A : ℕ → ℂ → ℂ}
variable {D : ℝ → ℝ} {U : ℂ → ℍ → ℂ}
open DeltaRankin
open scoped ENNReal
def integrand (h : ℕ) (g : ℕ → ℂ) (U : ℂ → ℍ → ℂ) (s : ℂ) (τ : ℍ) :=
  pair h g τ * U s τ
def tile (h : ℕ) (g : ℕ → ℂ) (U : ℂ → ℍ → ℂ) (G : SL) (s : ℂ) :=
  ∫ τ in ModularGroup.fdo, integrand h g U s (G • τ)
def stitched (h : ℕ) (g : ℕ → ℂ) (U : ℂ → ℍ → ℂ) (s : ℂ) :=
  (∑ v : Label (base^2), tile h g U (lift v) s) / Fold.mult (base^2)
namespace SmoothSeed
variable (hu : SmoothSeed h U) (hf : OGP.Form N (2*h) 1 g)
include hu hf
lemma tile_meas (G : SL) (hs : Region s) :
    Measurable (fun τ : ℍ => integrand h g U s (G • τ)) :=
  ((pair_cont hf).measurable.mul (hu.meas hs)).comp
    (continuous_const_smul (G : GL (Fin 2) ℝ)).measurable
lemma tile_bound (G : SL) (S : ℝ) :
    ∃ D : ℝ, ∀ τ ∈ ModularGroup.fdo, ∀ s ∈ strip S, ‖integrand h g U s (G • τ)‖ ≤ D := by
  obtain ⟨C,k,hC,hc⟩ := hu.bound S
  obtain ⟨D,hD,hd⟩ := Fold.control hf G k
  refine ⟨D*C,fun τ ht s hs => ?_⟩
  rw [integrand,norm_mul,pair_norm]
  apply (mul_le_mul_of_nonneg_left (hc s hs.1 hs.2.le _) (Fold.mag_nn ..)).trans
  rw [mul_comm C,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hd τ ht) hC
lemma tile_int (G : SL) (hs : Region s) :
    IntegrableOn (fun τ : ℍ => integrand h g U s (G • τ)) ModularGroup.fdo := by
  obtain ⟨D,hd⟩ := hu.tile_bound hf G (‖s‖+1)
  refine (integrableOn_const (C:=D) DM.fdo_fin.ne).mono'
    (hu.tile_meas hf G hs).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_fdo] with τ ht using hd τ ht s ⟨hs,by linarith⟩
lemma tile_diff (G : SL) (hs : Region s) : DifferentiableAt ℂ (tile h g U G) s := by
  let S := ‖s‖+1
  obtain ⟨D,hd⟩ := hu.tile_bound hf G S
  have hh : s ∈ strip S := ⟨hs,by unfold S;linarith⟩
  unfold tile
  refine Fold.local_holo (strip_open S) hh
    (fun w hw => (hu.tile_meas hf G hw.1).aestronglyMeasurable)
    (fun τ w hw => ((hu.diff hw.1 (G • τ)).const_mul _).differentiableWithinAt)
    (integrableOn_const (C:=D) DM.fdo_fin.ne) ?_
  filter_upwards [ae_restrict_mem measurableSet_fdo] with τ ht using hd τ ht
theorem stitched_diff (hs : Region s) : DifferentiableAt ℂ (stitched h g U) s := by
  unfold stitched
  exact (DifferentiableAt.fun_sum (fun v _ => hu.tile_diff hf (lift v) hs)).div_const _
lemma total_eq (hn : N ∣ base^2) (hr : Initial σ)
    (hs : Summable (values (weight h g σ) τ)) :
    ∑ v : Label (base^2), integrand h g U σ (lift v • τ) =
      Fold.mult (base^2) * folded (weight h g σ) τ := by
  have hp := periodic h g σ
  rw [← hp.total _ hs]
  exact sum_congr rfl fun v _ => (hu.agree hf hn hr (hp.shift_sum _ hs)).symm
theorem stitched_eq (hn : N ∣ base^2) (hr : Initial σ)
    (hi : IntegrableOn (weight h g σ) unitHorocycleStrip) :
    stitched h g U σ = ∫ z in unitHorocycleStrip, weight h g σ z := by
  have ht := weight_cont hf (s:=σ) (by rw [ofReal_re];exact hr.1.le)
  have hp := periodic h g σ
  have he : (∑ v : Label (base^2), tile h g U (lift v) σ) =
      Fold.mult (base^2) * ∫ z in unitHorocycleStrip, weight h g σ z := by
    rw [← (unfoldInt ht hp hi).2,← integral_const_mul]
    unfold tile
    rw [← integral_finsetSum _ (fun v _ => hu.tile_int hf (lift v) (Barnes.of_initial hr))]
    apply integral_congr_ae
    filter_upwards [Fold.ae_sum ht hp hi] with τ hτ using hu.total_eq hf hn hr hτ
  rw [stitched,he,mul_div_cancel_left₀ _ (Fold.mult_pos _)]
end SmoothSeed
end GLPrime.Eisen.Higher.Synthesis
end
end

-- Seed.Height
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectrum (Extension Frequency full)
open Barnes (Region Initial)
open Weyl (E E_norm)
open Fold (tower tower_one tower_pos)
open scoped UpperHalfPlane FourierTransform
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {σ X Y R D C S T y : ℝ} {ℓ : ℤ} {τ : ℍ}
variable {F : ℝ → ℤ → ℂ → ℂ} {B : ℝ → ℝ}
open scoped MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices DRMeasure
open DM (matrix SL Label lift)
open Unary (splitInt split_cast split_apply split_tsum)
open Fold (pos Period values sieve restricted)
variable {W : ℍ → ℂ} {Z : ℂ} {G : SL}
open Trace (ray rate ray_ne ray_neg sheet character ee)
open Fold (point)
variable {g : ℕ → ℂ} {n : ℤ} {a : ZMod q} {v t : ℝ}
open Weyl (fade fade_nn fade_sum Controlled controlled)
variable {A : ℕ → ℂ → ℂ}
variable {D : ℝ → ℝ} {U : ℂ → ℍ → ℂ}
def moment (j : ℕ) (b : ℝ) := (1/b) ^ (j+1) * Real.Gamma (j+1)
lemma moment_pos (j : ℕ) {b : ℝ} (hb : 0 < b) : 0 < moment j b := by
  unfold moment
  positivity
lemma moment_integral (j : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫ y : ℝ in Set.Ioi 0, y ^ j * Real.exp (-(b*y))) = moment j b := by
  have he := Real.integral_rpow_mul_exp_neg_mul_Ioi (show 0 < (j:ℝ)+1 by positivity) hb
  rw [Real.rpow_add_one (by positivity : (1/b:ℝ) ≠ 0)] at he
  simpa only [moment,add_sub_cancel_right,Real.rpow_natCast,pow_succ] using he
lemma moment_scale (j : ℕ) {b : ℝ} (_hb : 0 < b) (_hm : 0 < m) :
    moment j (b*m) = moment j b / (m:ℝ)^(j+1) := by
  simp only [moment,mul_inv,mul_pow,inv_pow,div_eq_mul_inv]
  ring
lemma moment_integrable (j : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun y : ℝ => y ^ j * Real.exp (-(b*y))) (Set.Ioi 0) := by
  simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(j:ℝ)) (by linarith) one_pos hb
lemma pulse_strip (h m : ℕ) (τ : ℍ) :
    (τ.im^2)⁻¹ * ‖pulse h m τ‖ =
      (m:ℝ)^(h+6) * (τ.im^(h+4)*Real.exp (-(2*π*m*τ.im))) := by
  rw [pulse_norm,mul_pow,← mul_assoc (2*π) (m:ℝ),show h+6=h+4+2 by omega,
    pow_add τ.im (h+4) 2]
  have hy := τ.im_pos
  field_simp
lemma pulse_integrable (h m : ℕ) : IntegrableOn (pulse h m) unitHorocycleStrip := by
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · rw [show pulse h 0 = (fun _ => 0) by funext x;exact pulse_zero h x]
    exact integrableOn_zero
  rw [integrableOn_iff_euclid measurableSet_strip,image_strip]
  exact Strip.dominate (pulse_cont h m) measurableSet_Ioi
    ((moment_integrable (h+4) (by positivity : 0 < 2*π*m)).const_mul ((m:ℝ)^(h+6)))
    (fun _ h => h) (fun τ _ => (pulse_strip h m τ).le)
lemma pulse_integral_norm (h m : ℕ) :
    (∫ τ in unitHorocycleStrip, ‖pulse h m τ‖) = moment (h+4) (2*π) * m := by
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · simp [pulse_zero]
  rw [integral_strip_eq (pulse_integrable h m).norm]
  apply Eq.trans (b:=(∫ y in Set.Ioi (0:ℝ),
    (m:ℝ)^(h+6) * (y^(h+4)*Real.exp (-(2*π*m*y)))))
  · refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    rw [← intervalIntegral.integral_smul]
    have he (x : ℝ) : ((y^2)⁻¹:ℝ) • ‖pulse h m (upperHalfPlaneAt (x,y))‖ =
        (m:ℝ)^(h+6)*(y^(h+4)*Real.exp (-(2*π*m*y))) := by
      simpa only [smul_eq_mul,upperHalfPlaneAt_im (p:=(x,y)) hy] using
        pulse_strip h m (upperHalfPlaneAt (x,y))
    simp_rw [he]
    simp
  rw [integral_const_mul,moment_integral _ (by positivity),moment_scale _ (by positivity) hm,
    show h+6=h+4+1+1 by omega,pow_succ]
  field_simp
end GLPrime.Eisen.Higher.Synthesis
end
end

-- Seed.Termwise
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectrum (Extension Frequency full)
open Barnes (Region Initial)
open Weyl (E E_norm)
open Fold (tower tower_one tower_pos)
open scoped UpperHalfPlane FourierTransform
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {σ X Y R D C S T y : ℝ} {ℓ : ℤ} {τ : ℍ}
variable {F : ℝ → ℤ → ℂ → ℂ} {B : ℝ → ℝ}
open scoped MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices DRMeasure
open DM (matrix SL Label lift)
open Unary (splitInt split_cast split_apply split_tsum)
open Fold (pos Period values sieve restricted)
variable {W : ℍ → ℂ} {Z : ℂ} {G : SL}
open Trace (ray rate ray_ne ray_neg sheet character ee)
open Fold (point)
variable {g : ℕ → ℂ} {n : ℤ} {a : ZMod q} {v t : ℝ}
open Weyl (fade fade_nn fade_sum Controlled controlled)
variable {A : ℕ → ℂ → ℂ}
variable {D : ℝ → ℝ} {U : ℂ → ℍ → ℂ}
open scoped ENNReal
lemma integrable_series {ι : Type*} [Countable ι] {V : ι → ℍ → ℂ} {μ : Measure ℍ}
    (hi : ∀ i, Integrable (V i) μ) (hm : AEStronglyMeasurable (fun x => ∑' i, V i x) μ)
    (hs : Summable (fun i => ∫ x, ‖V i x‖ ∂μ)) : Integrable (fun x => ∑' i, V i x) μ := by
  refine ⟨hm,lt_of_le_of_lt (lintegral_mono
    (show (fun x => ‖∑' i, V i x‖ₑ) ≤ fun x => ∑' i, ‖V i x‖ₑ from
      fun _ => eNorm_tsum_le_tsum_eNorm)) ?_⟩
  rw [lintegral_tsum (fun i => (hi i).aestronglyMeasurable.eNorm)]
  simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hs]
  exact ENNReal.ofReal_lt_top
def mode (h : ℕ) (g : ℕ → ℂ) (m : ℕ) (τ : ℍ) := pair h g τ * pulse h m τ
lemma mode_int (hf : OGP.Form N (2*h) 1 g) (m : ℕ) :
    IntegrableOn (mode h g m) unitHorocycleStrip := by
  obtain ⟨C,hC,hc⟩ := pair_bound hf
  refine ((pulse_integrable h m).norm.const_mul C).mono'
    ((pair_cont hf).mul (pulse_cont h m)).aestronglyMeasurable (.of_forall fun τ => ?_)
  rw [mode,norm_mul]
  exact mul_le_mul_of_nonneg_right (hc τ) (norm_nonneg _)
lemma mode_bound (hf : OGP.Form N (2*h) 1 g) :
    ∃ C : ℝ, ∀ m : ℕ, (∫ τ in unitHorocycleStrip, ‖mode h g m τ‖) ≤ C * m := by
  obtain ⟨C,hC,hc⟩ := pair_bound hf
  refine ⟨C*moment (h+4) (2*π),fun m => ?_⟩
  refine (integral_mono (mode_int hf m).norm ((pulse_integrable h m).norm.const_mul C)
    (fun τ => ?_)).trans_eq ?_
  · rw [mode,norm_mul]
    exact mul_le_mul_of_nonneg_right (hc τ) (norm_nonneg _)
  · rw [integral_const_mul,pulse_integral_norm,mul_assoc]
def sample (h : ℕ) (g : ℕ → ℂ) (s : ℂ) (i : ℕ × ℕ) (τ : ℍ) :=
  scaled s i.1 i.2 * mode h g i.2 τ
lemma sample_eq (h : ℕ) (g : ℕ → ℂ) (s : ℂ) (τ : ℍ) :
    (∑' i, sample h g s i τ) = weight h g s τ := by
  rw [weight,seed,← tsum_mul_left]
  exact tsum_congr fun i => by rw [sample,mode,scaled_component,mul_left_comm]
lemma sample_int (hf : OGP.Form N (2*h) 1 g) (s : ℂ) (i : ℕ × ℕ) :
    IntegrableOn (sample h g s i) unitHorocycleStrip := (mode_int hf i.2).const_mul _
lemma sample_abs (hf : OGP.Form N (2*h) 1 g) (hs : 2 ≤ s.re) :
    Summable (fun i => ∫ τ in unitHorocycleStrip, ‖sample h g s i τ‖) := by
  obtain ⟨C,hC⟩ := mode_bound hf
  refine Summable.of_nonneg_of_le (fun i => integral_nonneg (fun _ => norm_nonneg _))
    (fun i => ?_) ((scaled_sum_m hs).mul_left C)
  simp only [sample,norm_mul,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (hC i.2) (norm_nonneg _)).trans_eq (mul_left_comm ..)
lemma weight_int (hf : OGP.Form N (2*h) 1 g) (hs : 2 ≤ s.re) :
    IntegrableOn (weight h g s) unitHorocycleStrip := by
  have he := funext (sample_eq h g s)
  rw [← he]
  exact integrable_series (sample_int hf s) (he.symm ▸ (weight_cont hf hs).aestronglyMeasurable)
    (sample_abs hf hs)
lemma sample_hasSum (hf : OGP.Form N (2*h) 1 g) (hs : 2 ≤ s.re) :
    HasSum (fun i => ∫ τ in unitHorocycleStrip, sample h g s i τ)
      (∫ τ in unitHorocycleStrip, weight h g s τ) := by
  simpa only [sample_eq] using hasSum_integral_of_summable_integral_norm
    (sample_int hf s) (sample_abs hf hs)
end GLPrime.Eisen.Higher.Synthesis
end
end

-- Seed.Mode
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectrum (Extension Frequency full)
open Barnes (Region Initial)
open Weyl (E E_norm)
open Fold (tower tower_one tower_pos)
open scoped UpperHalfPlane FourierTransform
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {σ X Y R D C S T y : ℝ} {ℓ : ℤ} {τ : ℍ}
variable {F : ℝ → ℤ → ℂ → ℂ} {B : ℝ → ℝ}
open scoped MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices DRMeasure
open DM (matrix SL Label lift)
open Unary (splitInt split_cast split_apply split_tsum)
open Fold (pos Period values sieve restricted)
variable {W : ℍ → ℂ} {Z : ℂ} {G : SL}
open Trace (ray rate ray_ne ray_neg sheet character ee)
open Fold (point)
variable {g : ℕ → ℂ} {n : ℤ} {a : ZMod q} {v t : ℝ}
open Weyl (fade fade_nn fade_sum Controlled controlled)
variable {A : ℕ → ℂ → ℂ}
variable {D : ℝ → ℝ} {U : ℂ → ℍ → ℂ}
open Strip (tone interval)
open OGP (line waveFun)
lemma on_line (h : ℕ) (g : ℕ → ℂ) (m : ℕ) (hy : 0 < y) (x : ℝ) :
    mode h g m (upperHalfPlaneAt (x,y)) =
      ((y:ℂ)^h * (m*y)^(h+6)*Strip.rate m y) *
        conj (tone m x * waveFun g (line y hy x)) := by
  have hp : upperHalfPlaneAt (x,y) = line y hy x := by
    apply UpperHalfPlane.ext
    simpa [OGP.line] using upperHalfPlaneAt_coe (x:=x) hy
  have he : ee (m*(line y hy x:ℂ)) = conj (Strip.rate m y * tone m x) := by
    rw [← Strip.wave_line m x hy,starRingEnd_self_apply,Registry.Heat.wave,ee]
    congr 1
    ring
  rw [hp,mode,pair,pulse,he,OGP.line_im,map_mul,map_mul,Strip.rate,conj_ofReal,waveFun]
  ring
lemma horizontal (hf : OGP.Form N (2*h) 1 g) (m : ℕ) (hy : 0 < y) :
    ((y^2)⁻¹:ℝ) • (∫ x in (0:ℝ)..1, mode h g m (upperHalfPlaneAt (x,y))) =
      ((m:ℂ)^(h+6) * conj (g m)) * (↑(y^(2*h+4) * Real.exp (-(4*π*m*y))):ℂ) := by
  have he : Strip.rate m y * Strip.rate m y = ↑(Real.exp (-(4*π*m*y))) := by
    rw [Strip.rate,← ofReal_mul,← Real.exp_add]
    congr 2;ring
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Ico_eq_integral_Ioc]
  simp_rw [on_line h g m hy]
  rw [integral_const_mul,integral_conj,show Set.Ico (0:ℝ) 1 = interval from rfl,
    Strip.read_coeff hf hy m,map_mul,ofReal_mul,← he,Complex.real_smul,ofReal_inv,
    ofReal_pow,ofReal_pow,mul_pow,pow_add _ (2*h),pow_mul',sq ((y:ℂ)^h),
    Strip.rate,conj_ofReal]
  have hy' := ofReal_ne_zero.mpr hy.ne'
  rw [pow_add (y:ℂ) h 6]
  field_simp
lemma height_cast (u : ℝ → ℝ) :
    (↑(∫ y in Set.Ioi (0:ℝ), u y):ℂ) = ∫ y in Set.Ioi (0:ℝ), (u y:ℂ) :=
  (integral_ofReal (𝕜:=ℂ) (f:=u)).symm
lemma integral_mode (hf : OGP.Form N (2*h) 1 g) (hm : 0 < m) :
    (∫ τ in unitHorocycleStrip, mode h g m τ) =
      (m:ℂ)^(h+6) * conj (g m) * (moment (2*h+4) (4*π*m):ℂ) := by
  rw [integral_strip_eq (mode_int hf m),← moment_integral _ (by positivity),
    height_cast,← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun y hy => horizontal hf m hy
end GLPrime.Eisen.Higher.Synthesis
end
end

-- Seed.Normalize
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectrum (Extension Frequency full)
open Barnes (Region Initial)
open Weyl (E E_norm)
open Fold (tower tower_one tower_pos)
open scoped UpperHalfPlane FourierTransform
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {σ X Y R D C S T y : ℝ} {ℓ : ℤ} {τ : ℍ}
variable {F : ℝ → ℤ → ℂ → ℂ} {B : ℝ → ℝ}
open scoped MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices DRMeasure
open DM (matrix SL Label lift)
open Unary (splitInt split_cast split_apply split_tsum)
open Fold (pos Period values sieve restricted)
variable {W : ℍ → ℂ} {Z : ℂ} {G : SL}
open Trace (ray rate ray_ne ray_neg sheet character ee)
open Fold (point)
variable {g : ℕ → ℂ} {n : ℤ} {a : ZMod q} {v t : ℝ}
open Weyl (fade fade_nn fade_sum Controlled controlled)
variable {A : ℕ → ℂ → ℂ}
variable {D : ℝ → ℝ} {U : ℂ → ℍ → ℂ}
def arch (h : ℕ) := (moment (2*h+4) (4*π):ℂ)
lemma arch_ne (h : ℕ) : arch h ≠ 0 :=
  ofReal_ne_zero.mpr (moment_pos _ (by positivity)).ne'
lemma norm_scale (h : ℕ) (hm : 0 < m) :
    (↑((m:ℝ)^((((2*h:ℕ):ℝ)-1)/2)):ℂ) = (m:ℂ)^h / rad m := by
  rw [show (((2*h:ℕ):ℝ)-1)/2 = h-(1/2:ℝ) by push_cast;ring,
    Real.rpow_sub (by positivity),Real.rpow_natCast,← Real.sqrt_eq_rpow,ofReal_div,
    ofReal_pow,ofReal_natCast,rad]
lemma norm_match (h : ℕ) (hm : 0 < m) :
    raw m * (m:ℂ)^(h+6) * (moment (2*h+4) (4*π*m):ℂ) =
      arch h / (↑((m:ℝ)^((((2*h:ℕ):ℝ)-1)/2)):ℂ) := by
  rw [norm_scale h hm,moment_scale _ (by positivity) hm,raw_eq hm,ofReal_div,
    ofReal_pow,ofReal_natCast,arch,pow_add _ h 6,pow_add _ (2*h+4) 1,pow_add _ (2*h) 4,
    pow_mul' (m:ℂ) 2 h]
  have hn := rad_ne hm
  have h₀ : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp
  rw [rad_sq]
lemma normalized_mode (hf : OGP.Form N (2*h) 1 g) (hm : 0 < m) :
    raw m * (∫ τ in unitHorocycleStrip, mode h g m τ) =
      arch h * conj (OGP.normalized (2*h) g m) := by
  rw [integral_mode hf hm,OGP.normalized,map_div₀,conj_ofReal]
  linear_combination conj (g m) * norm_match h hm
def mixedTerm (k : ℕ) (g : ℕ → ℂ) (s : ℂ) (i : ℕ × ℕ) :=
  power s (i.1^2*i.2) * active i.1 i.2 * conj (OGP.normalized k g i.2)
def mixed (k : ℕ) (g : ℕ → ℂ) (s : ℂ) := ∑' i, mixedTerm k g s i
lemma sample_integral (hf : OGP.Form N (2*h) 1 g) (s : ℂ) (i : ℕ × ℕ) :
    (∫ τ in unitHorocycleStrip, sample h g s i τ) =
      arch h * mixedTerm (2*h) g s i := by
  rcases i with ⟨d,m⟩
  simp only [sample,integral_const_mul,scaled,Weyl.coeff,mixedTerm]
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · simp [power_zero]
  rw [mul_assoc,mul_assoc,normalized_mode hf hm]
  ring
end GLPrime.Eisen.Higher.Synthesis
end
end

-- Seed.Result
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectrum (Extension Frequency full)
open Barnes (Region Initial)
open Weyl (E E_norm)
open Fold (tower tower_one tower_pos)
open scoped UpperHalfPlane FourierTransform
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {σ X Y R D C S T y : ℝ} {ℓ : ℤ} {τ : ℍ}
variable {F : ℝ → ℤ → ℂ → ℂ} {B : ℝ → ℝ}
open scoped MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices DRMeasure
open DM (matrix SL Label lift)
open Unary (splitInt split_cast split_apply split_tsum)
open Fold (pos Period values sieve restricted)
variable {W : ℍ → ℂ} {Z : ℂ} {G : SL}
open Trace (ray rate ray_ne ray_neg sheet character ee)
open Fold (point)
variable {g : ℕ → ℂ} {n : ℤ} {a : ZMod q} {v t : ℝ}
open Weyl (fade fade_nn fade_sum Controlled controlled)
variable {A : ℕ → ℂ → ℂ}
variable {D : ℝ → ℝ} {U : ℂ → ℍ → ℂ}
theorem mixed_hasSum (hf : OGP.Form N (2*h) 1 g) (hs : 2 ≤ s.re) :
    HasSum (mixedTerm (2*h) g s)
      ((∫ τ in unitHorocycleStrip, weight h g s τ) / arch h) := by
  refine ((sample_hasSum hf hs).div_const (arch h)).congr_fun ?_
  intro i
  rw [sample_integral hf,mul_div_cancel_left₀ _ (arch_ne h)]
lemma mixed_analytic_right (hf : OGP.Form N (2*h) 1 g) (hs : 2 < s.re) :
    AnalyticAt ℂ (mixed (2*h) g) s := by
  have ho : IsOpen {z : ℂ | 2 < z.re} := isOpen_lt continuous_const continuous_re
  have hn := (mixed_hasSum hf (s:=2) (by norm_num)).summable.norm
  refine (Complex.differentiableOn_tsum_of_summable_norm
    (F:=fun i z => mixedTerm (2*h) g z i) hn ?_ ho ?_).analyticAt (ho.mem_nhds hs)
  · intro i z _
    exact ((((power_diff (i.1^2*i.2)).mul_const _).mul_const _).differentiableAt).differentiableWithinAt
  intro i z hz
  have h' : 2 < z.re := hz
  simp only [mixedTerm,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  by_cases hx : i.1^2*i.2 = 0
  · simp [hx,power_zero]
  rw [power_norm _ hx,power_norm _ hx,fade,fade,Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (by simpa using neg_le_neg h'.le) (Real.log_natCast_nonneg _)
theorem mixed_continuation (hk : data.k = 2*h) (hf : OGP.Form N (2*h) 1 g)
    (hn : N ∣ base^2) :
    ∃ P : ℂ → ℂ, (∀ s : ℂ, Region s → AnalyticAt ℂ P s) ∧
      ∀ σ : ℝ, Initial σ → P σ = mixed (2*h) g σ := by
  have hh : 0 < h := by have := hf.weight;omega
  obtain ⟨U,hu⟩ := smooth_seed hh hk
  let P := fun z => stitched h g U z / arch h
  have hd : DifferentiableOn ℂ P {s | Region s} :=
    fun _ hs => ((hu.stitched_diff hf hs).div_const _).differentiableWithinAt
  refine ⟨P,hd.analyticOnNhd region_open,fun σ hs => ?_⟩
  have ht : 2 ≤ (σ:ℂ).re := hs.1.le
  exact (congrArg (· / arch h) (hu.stitched_eq hf hn hs (weight_int hf ht))).trans
    (mixed_hasSum hf ht).tsum_eq.symm
end GLPrime.Eisen.Higher.Synthesis
end
end

-- Seed.Continue
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Synthesis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectrum (Extension Frequency full)
open Barnes (Region Initial)
open Weyl (E E_norm)
open Fold (tower tower_one tower_pos)
open scoped UpperHalfPlane FourierTransform
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {σ X Y R D C S T y : ℝ} {ℓ : ℤ} {τ : ℍ}
variable {F : ℝ → ℤ → ℂ → ℂ} {B : ℝ → ℝ}
open scoped MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices DRMeasure
open DM (matrix SL Label lift)
open Unary (splitInt split_cast split_apply split_tsum)
open Fold (pos Period values sieve restricted)
variable {W : ℍ → ℂ} {Z : ℂ} {G : SL}
open Trace (ray rate ray_ne ray_neg sheet character ee)
open Fold (point)
variable {g : ℕ → ℂ} {n : ℤ} {a : ZMod q} {v t : ℝ}
open Weyl (fade fade_nn fade_sum Controlled controlled)
variable {A : ℕ → ℂ → ℂ}
variable {D : ℝ → ℝ} {U : ℂ → ℍ → ℂ}
def overlap : Set ℂ := {s | 2 < s.re ∧ s.re < 17/8}
lemma overlap_pre : IsPreconnected overlap :=
  ((convex_halfSpace_re_gt (2:ℝ)).inter (convex_halfSpace_re_lt (17/8))).isPreconnected
lemma agree_initial {P R : ℂ → ℂ} (hp : AnalyticOnNhd ℂ P overlap)
    (hr : AnalyticOnNhd ℂ R overlap) (he : ∀ x : ℝ, Initial x → P x = R x) :
    Set.EqOn P R overlap := by
  let x : ℝ := 33/16
  have hx : Initial x := by norm_num [Initial,x]
  refine hp.eqOn_of_preconnected_of_frequently_eq hr overlap_pre
    (show (x:ℂ) ∈ overlap from hx) ?_
  have ht : Tendsto Complex.ofReal (𝓝[≠] x) (𝓝[≠] (x:ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact ofReal_injective.ne hy
  apply ht.frequently
  refine Eventually.frequently ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hx.1 hx.2)] with y hy
  exact he y hy
theorem analytic_continuation (hk : data.k = 2*h) (hf : OGP.Form N (2*h) 1 g)
    (hn : N ∣ base^2) :
    ∃ P : ℂ → ℂ, (∀ s : ℂ, 3/8 < s.re → AnalyticAt ℂ P s) ∧
      ∀ s : ℂ, 2 < s.re → P s = mixed (2*h) g s := by
  obtain ⟨F,hF,he⟩ := mixed_continuation hk hf hn
  have hg := agree_initial (P:=F) (R:=mixed (2*h) g)
    (fun s hs => hF s ⟨by linarith [hs.1],hs.2⟩) (fun _ hs => mixed_analytic_right hf hs.1) he
  refine ⟨fun s => if 2 < s.re then mixed (2*h) g s else F s,fun s hs => ?_,
    fun s ht => ite_eq_left ht⟩
  by_cases ht : 2 < s.re
  · refine (mixed_analytic_right hf ht).congr ?_
    filter_upwards [(isOpen_lt (continuous_const (y:=(2:ℝ))) continuous_re).eventually_mem ht]
      with w hw
    exact (ite_eq_left hw).symm
  have hu : Region s := ⟨hs,by linarith⟩
  refine (hF s hu).congr ?_
  filter_upwards [region_open.eventually_mem hu] with w hw
  split
  next hh => exact hg ⟨hh,hw.2⟩
  rfl
end GLPrime.Eisen.Higher.Synthesis
end
end

-- TransformR.Right
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.SecondOrder
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Voronoi
theorem atom_eq (s : ℂ) (p : ℕ × ℕ) :
    atom s p = (↑(‖active p.1 p.2‖^2):ℂ) *
      cexp (-s*(↑(2*Real.log p.1+Real.log p.2):ℂ)) := by
  by_cases h : p.1*p.2 = 0
  · rw [atom_zero h]
    rcases mul_eq_zero.mp h with h|h
    · simp [active,h,Voronoi.symm 0,A_zero]
    simp [active,h,A_zero]
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
  rw [atom,zterm_eq _ h₁,zterm_eq _ h₂,mul_assoc,← exp_add]
  push_cast
  ring_nf
lemma atom_bound {t : ℝ} (p : ℕ × ℕ) (ht : t ≤ s.re) :
    ‖atom s p‖ ≤ ‖atom t p‖ := by
  rw [atom_eq,atom_eq,norm_mul,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simp only [norm_exp,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,neg_re,Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (neg_le_neg ht)
    (add_nonneg (mul_nonneg (by norm_num) (OffDiagonal.Lnn _)) (OffDiagonal.Lnn _))
lemma diagonal_right (hs : 1 < s.re) : AnalyticAt ℂ diagonal s := by
  obtain ⟨t,ht,ht'⟩ := exists_between hs
  have ho : IsOpen {z : ℂ | t < z.re} := isOpen_lt continuous_const continuous_re
  refine (Complex.differentiableOn_tsum_of_summable_norm
    (F:=fun p z => atom z p) (atom_sum (Λ:=Λ) (s:=t) ht).norm ?_ ho
    (fun p z hz => atom_bound p (le_of_lt hz))).analyticAt (ho.mem_nhds ht')
  intro p
  simp_rw [atom_eq]
  fun_prop
end GLPrime.Eisen.Higher.SecondOrder
end
end

-- TransformR.Continue
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.SecondOrder
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def divisor (s : ℂ) := aux s * missing (3*s-1) * zeta (3*s) * weight s
lemma divisor_ne {t : ℝ} (ht : (t:ℂ) ∈ strip) : divisor t ≠ 0 := by
  have hu : 3/8 < t := ht.1
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (aux_ne ht)
    (missing_ne (by simp;linarith))) (zeta_ne (by simp;linarith))) (weight_ne ht)
lemma divisor_diff (h : s ∈ strip) : DifferentiableAt ℂ divisor s := by
  have hh : 1 < (3*s).re := by simp;linarith [h.1]
  exact (((aux_diff h).mul ((missing_diff _).comp s
    (show DifferentiableAt ℂ (fun z => 3*z-1) s by fun_prop))).mul
      ((zeta_diff hh).comp s (show DifferentiableAt ℂ (fun z => 3*z) s by fun_prop))).mul
        (weight_diff h)
def glue (F : ℂ → ℂ) (s : ℂ) :=
  if 1 < s.re then (s-1)*diagonal s else 3*F s / divisor s
lemma glue_eval {F : ℂ → ℂ} (he : 1 < s.re →
    F s = (s-1)*(s-2/3)*(series s * weight s)) (hn : divisor s ≠ 0) :
    glue F s = 3*F s / divisor s := by
  rw [glue]
  split
  next hs =>
    have hz : 3*s-1 ≠ 1 := fun he => by
      have h := s31 hs
      rw [he,one_re] at h
      exact lt_irrefl _ h
    rw [eq_div_iff hn,he hs,global_split hs,divisor,aux,Z_right (s31 hs),zeta_eq hz]
    ring
  rfl
theorem analytic_continuation :
    ∃ R : ℂ → ℂ, (∀ t : ℝ, 3/8 < t → AnalyticAt ℂ R t) ∧
      ∀ s : ℂ, 1 < s.re → R s = (s-1)*diagonal s := by
  obtain ⟨F,hd,he⟩ := analytic_numerator (Λ:=Λ)
  refine ⟨glue F,fun t ht => ?_,fun s hs => ite_eq_left hs⟩
  by_cases h : 1 < (t:ℂ).re
  · have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
    refine ((analyticAt_id.sub (analyticAt_const (v:=(1:ℂ)))).mul (diagonal_right h)).congr ?_
    filter_upwards [ho.mem_nhds h] with w hw
    simp [glue,show 1 < w.re from hw]
  have hu : (t:ℂ) ∈ strip := ⟨ht,by linarith⟩
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [strip_open.eventually_mem hu,
    (divisor_diff hu).continuousAt.eventually_ne (divisor_ne hu)] with z hz hn
  have hg := divisor_diff hz
  apply (((hd _ hz).const_mul 3).div hg hn).congr_of_eventuallyEq
  filter_upwards [strip_open.eventually_mem hz,hg.continuousAt.eventually_ne hn] with w hw hn'
  exact glue_eval (he _ hw) hn'
end GLPrime.Eisen.Higher.SecondOrder
end
end

-- SecondLog.Pack
section
namespace GLPrime.BaseSecondLogPack
alias tsum_subtypeBase := tsum_subtype
end GLPrime.BaseSecondLogPack
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.SecondLog
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Real (log exp)
variable {A C : ℝ} {a b : ℕ → ℂ}
open GLPrime.Line.Series (current current_deriv excess selected selected_sum selected_bound bounded_sum bounded_abs)
open Complex
open Synthesis (power power_zero)
variable {W : ℕ → ℕ → ℂ}
def liftSquare (a : ℕ → ℂ) (n : ℕ) := if IsSquare n then a n.sqrt else 0
lemma lift_square (a : ℕ → ℂ) (n : ℕ) : liftSquare a (n^2) = a n := by
  rw [liftSquare,ite_eq_left ⟨n,sq n⟩,sq,Nat.sqrt_eq]
lemma square_inj : Function.Injective (fun n : ℕ => n^2) :=
  fun _ _ he => (pow_left_inj₀ (by omega) (by omega) two_ne_zero).mp he
lemma lift_L (a : ℕ → ℂ) (s : ℂ) : LSeries (liftSquare a) s = LSeries a (2*s) := by
  have he : Function.support (LSeries.term (liftSquare a) s) ⊆ Set.range (fun n : ℕ => n^2) := by
    intro n hn
    by_cases hp : IsSquare n
    · obtain ⟨m,rfl⟩ := hp
      exact ⟨m,sq m⟩
    exact (hn (by simp [LSeries.term,liftSquare,hp])).elim
  rw [LSeries,← square_inj.tsum_eq he,LSeries]
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  rw [LSeries.term_of_ne_zero (pow_ne_zero _ hn),lift_square,LSeries.term_of_ne_zero hn,
    sq,Nat.cast_mul,natCast_mul_natCast_cpow,two_mul,cpow_add _ _ (Nat.cast_ne_zero.mpr hn)]
def box (W : ℕ → ℕ → ℂ) (d m : ℕ) := liftSquare (fun n => W n m) d
def pack (W : ℕ → ℕ → ℂ) (n : ℕ) :=
  ∑ a ∈ n.divisorsAntidiagonal, box W a.1 a.2
lemma box_square (W : ℕ → ℕ → ℂ) (d m : ℕ) : box W (d^2) m = W d m :=
  lift_square _ _
lemma pack_zero (W : ℕ → ℕ → ℂ) : pack W 0 = 0 := by simp [pack]
lemma pack_one (W : ℕ → ℕ → ℂ) : pack W 1 = W 1 1 := by simp [pack,box,liftSquare]
def weighted (W : ℕ → ℕ → ℂ) (s : ℂ) (i : ℕ × ℕ) := power s (i.1^2*i.2) * W i.1 i.2
def lifted (W : ℕ → ℕ → ℂ) (s : ℂ) (i : ℕ × ℕ) := power s (i.1*i.2) * box W i.1 i.2
lemma lift_sum (h : HasSum (weighted W s) z) : HasSum (lifted W s) z := by
  have ht : Function.Injective (fun i : ℕ × ℕ => (i.1^2,i.2)) :=
    square_inj.prodMap Function.injective_id
  apply (ht.hasSum_iff ?_).mp
  · exact h.congr_fun fun ⟨d,m⟩ => by simp [lifted,weighted,box_square]
  rintro ⟨d,m⟩ hn
  have hd : ¬IsSquare d := by
    rintro ⟨j,rfl⟩
    exact hn ⟨(j,m),Prod.ext (sq _) rfl⟩
  simp [lifted,box,liftSquare,hd]
lemma term_power (a : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    LSeries.term a s n = power s n * a n := by
  by_cases hn : n = 0
  · simp [hn,power_zero]
  rw [LSeries.term_of_ne_zero hn,power,LSeries.term_of_ne_zero hn]
  ring
lemma pack_sum (h : HasSum (weighted W s) z) : HasSum (LSeries.term (pack W) s) z := by
  let key := fun p : ℕ × ℕ => p.1*p.2
  refine ((lift_sum h).tsum_fiberwise key).congr_fun fun n => ?_
  rw [GLPrime.BaseSecondLogPack.tsum_subtypeBase,tsum_eq_sum (s:=n.divisorsAntidiagonal)]
  · rw [term_power,pack,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have ht := (Nat.mem_divisorsAntidiagonal.mp hi).1
    rw [Set.indicator_of_mem (show i ∈ key ⁻¹' {n} from ht),lifted,ht]
  intro i hi
  by_cases hh : i.1*i.2=n
  · have hn : n=0 := by
      by_contra hn
      exact hi (Nat.mem_divisorsAntidiagonal.mpr ⟨hh,hn⟩)
    rw [Set.indicator_of_mem (show i ∈ key ⁻¹' {n} from hh),lifted,hh,hn,power_zero,zero_mul]
  exact Set.indicator_of_notMem (show i ∉ key ⁻¹' {n} from hh) _
end GLPrime.Eisen.Higher.SecondLog
end
end

-- SecondLog.PackRules
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.SecondLog
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Real (log exp)
variable {A C : ℝ} {a b : ℕ → ℂ}
open GLPrime.Line.Series (current current_deriv excess selected selected_sum selected_bound bounded_sum bounded_abs)
open Complex
open Synthesis (power power_zero)
variable {W : ℕ → ℕ → ℂ}
def PairMul (W : ℕ → ℕ → ℂ) := ∀ {d m e n : ℕ}, (d*m).Coprime (e*n) →
    W (d*e) (m*n) = W d m * W e n
lemma PairMul.box (h : PairMul W) : PairMul (SecondLog.box W) := by
  intro d m e n hc
  have hh := hc.of_dvd_left (dvd_mul_right d m) |>.of_dvd_right (dvd_mul_right e n)
  have he : IsSquare (d*e) ↔ IsSquare d ∧ IsSquare e :=
    ⟨fun hs => ⟨Adjoint.square_of_coprime hh hs,
      Adjoint.square_of_coprime hh.symm (mul_comm d e ▸ hs)⟩,
      fun ⟨hd,he⟩ => hd.mul he⟩
  by_cases hd : IsSquare d
  · by_cases hx : IsSquare e
    · obtain ⟨a,rfl⟩ := hd
      obtain ⟨b,rfl⟩ := hx
      rw [← sq,← sq b,← mul_pow,box_square,box_square,box_square]
      apply h
      exact (hc.of_dvd_left (mul_dvd_mul (dvd_mul_right a a) (dvd_refl m))).of_dvd_right
        (mul_dvd_mul (dvd_mul_right b b) (dvd_refl n))
    simp [SecondLog.box,liftSquare,he,hx]
  simp [SecondLog.box,liftSquare,he,hd]
lemma PairMul.pack (h : PairMul W) (m n : ℕ) (hc : m.Coprime n) :
    SecondLog.pack W (m*n) = SecondLog.pack W m * SecondLog.pack W n := by
  unfold SecondLog.pack
  rw [Quartic.sum_split hc (SecondLog.box W),sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b hb => h.box ?_
  rw [(Nat.mem_divisorsAntidiagonal.mp ha).1,(Nat.mem_divisorsAntidiagonal.mp hb).1]
  exact hc
lemma pack_power (W : ℕ → ℕ → ℂ) (hp : p.Prime) (j : ℕ) :
    pack W (p^j) = ∑ i ∈ range (j+1), box W (p^i) (p^(j-i)) := by
  rw [pack,Nat.sum_divisorsAntidiagonal (box W),Nat.sum_divisors_prime_pow hp]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.pow_div (Nat.le_of_lt_succ (mem_range.mp hi)) hp.pos]
lemma box_prime (W : ℕ → ℕ → ℂ) (hp : p.Prime) (n : ℕ) : box W p n = 0 := by
  have hh : ¬IsSquare p := by simpa [Adjoint.square_power hp] using
    (show ¬IsSquare (p^1) from mt (Adjoint.square_power hp).mp (by decide))
  simp [box,liftSquare,hh]
lemma box_one (W : ℕ → ℕ → ℂ) (n : ℕ) : box W 1 n = W 1 n := by simp [box,liftSquare]
lemma pack_prime (W : ℕ → ℕ → ℂ) (hp : p.Prime) : pack W p = W 1 p := by
  simpa [sum_range_succ,box_one,box_prime W hp] using pack_power W hp 1
lemma pack_square (W : ℕ → ℕ → ℂ) (hp : p.Prime) :
    pack W (p^2) = W 1 (p^2) + W p 1 := by
  simpa [sum_range_succ,box_one,box_prime W hp,box_square] using pack_power W hp 2
lemma box_power_even (W : ℕ → ℕ → ℂ) (hp : p.Prime) (i m : ℕ) :
    box W (p^i) m = if Even i then W (p^(i/2)) m else 0 := by
  by_cases hh : Even i
  · rw [ite_eq_left hh]
    obtain ⟨j,rfl⟩ := hh
    rw [show (j+j)/2=j by omega,pow_add,← sq,box_square]
  simp [box,liftSquare,mt (Adjoint.square_power hp).mp hh,hh]
end GLPrime.Eisen.Higher.SecondLog
end
end

-- SecondLog.Packed
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.SecondLog
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Real (log exp)
variable {A C : ℝ} {a b : ℕ → ℂ}
open GLPrime.Line.Series (current current_deriv excess selected selected_sum selected_bound bounded_sum bounded_abs)
open Complex
open Synthesis (power power_zero)
variable {W : ℕ → ℕ → ℂ}
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def Wide := ∀ p : ℕ, p.Prime → (p:ℝ) < (4*8192)^4 → p ∣ base
structure PairRules (W : ℕ → ℕ → ℂ) : Prop where
  one : W 1 1 = 1
  mul : PairMul W
  powers : ∀ {p : ℕ}, p.Prime → ∀ i j : ℕ, ‖W (p^i) (p^j)‖ ≤ (i+1:ℝ)^6 * (j+1:ℝ)^6
  clean : ∀ d m, ¬(d^2*m).Coprime base → W d m = 0
  sum : ∀ s : ℂ, 2 < s.re → Summable (weighted W s)
namespace PairRules
variable (hw : PairRules W)
include hw
lemma powers_pack (hp : p.Prime) (j : ℕ) :
    ‖pack W (p^j)‖ ≤ (8192:ℝ)^j := by
  rw [pack_power W hp]
  apply (norm_sum_le ..).trans
  apply (sum_le_sum (g:=fun _ => (j+1:ℝ)^6 * (j+1:ℝ)^6) ?_).trans
  · rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
      show (8192:ℝ)=2^13 by norm_num,← pow_mul,mul_comm 13,pow_mul]
    have ht : (j:ℝ)+1 ≤ 2^j := by exact_mod_cast (show j+1 ≤ 2^j from Nat.lt_two_pow_self)
    exact le_trans (le_of_eq (by ring)) (pow_le_pow_left₀ (by positivity) ht 13)
  intro i hi
  rw [box_power_even _ hp]
  split
  · refine (hw.powers hp (i/2) (j-i)).trans ?_
    have hi' : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
    gcongr <;> omega
  rw [norm_zero];positivity
lemma sparse_pack (h : Wide) (hp : p.Prime) (hl : (p:ℝ)<(4*8192)^4) (hj : 0 < j) :
    pack W (p^j) = 0 := by
  rw [pack]
  apply sum_eq_zero
  intro i hi
  have ht := (Nat.mem_divisorsAntidiagonal.mp hi).1
  rw [box,liftSquare]
  split
  · rename_i hs
    apply hw.clean
    obtain ⟨r,hr⟩ := hs
    have he : i.1.sqrt^2 * i.2 = p^j := by rw [hr,Nat.sqrt_eq,sq,← hr,ht]
    rw [he,Nat.coprime_pow_left_iff hj,hp.coprime_iff_not_dvd]
    exact not_not.mpr (h p hp hl)
  rfl
theorem euler (h : Wide) : Euler (pack W) 8192 where
  lower := by norm_num
  zero := pack_zero _
  one := (pack_one _).trans hw.one
  mult := PairMul.pack hw.mul
  powers := fun _ hp => hw.powers_pack hp
  sparse := fun _ hp hl _ hj => hw.sparse_pack h hp hl hj
  converges := fun _ hs => (pack_sum (hw.sum _ hs).hasSum).summable
end PairRules
end GLPrime.Eisen.Higher.SecondLog
end
end

-- SecondLog.Factors
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.SecondLog
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Real (log exp)
variable {A C : ℝ} {a b : ℕ → ℂ}
open GLPrime.Line.Series (current current_deriv excess selected selected_sum selected_bound bounded_sum bounded_abs)
open Complex
open Synthesis (power power_zero)
variable {W : ℕ → ℕ → ℂ}
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Voronoi hiding normalized
open OGP (Form normalized wt)
open GLPrime.Line.Series (norm_mult abs_power normalized_rec)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable {h i : ℕ}
def value (n : ℕ) := normalized data.k data.c n
def self (d m : ℕ) := (↑(‖active d m‖^2) : ℂ)
def cross (d m : ℕ) := active d m * conj (value m)
lemma active_one : active 1 1 = 1 := by simp [active,A_one,(Sym.coeff_mul 2).map_one]
lemma value_one : value 1 = 1 := by simp [value,normalized,data.form.one]
lemma value_zero : value 0 = 0 := by simp [value,normalized,data.form.zero]
lemma value_power (hp : p.Prime) (j : ℕ) : ‖value (p^j)‖ ≤ (j:ℝ)+1 := by
  by_cases hd : p ∣ data.L
  · rw [value,GLPrime.Local.ramified_normalized data.form hp hd,norm_pow]
    exact (pow_le_one₀ (norm_nonneg _) (data.bad p hp hd)).trans (by linarith)
  rw [value,← HolShift.absolute,abs_power data.form hp hd]
  exact GLPrime.Line.Satake.P_le (HolShift.absolute_nn _ _ _) (data.good p hp hd) j
lemma active_power (hp : p.Prime) (i j : ℕ) :
    ‖active (p^i) (p^j)‖ ≤ ((i:ℝ)+1)^3 * ((j:ℝ)+1)^2 := by
  rw [active]
  split
  · simpa [Quartic.tauD,tau,Nat.divisors_prime_pow hp] using Weyl.A_bound (Δ₀:=Δ₀) (p^i) (p^j)
  rw [norm_zero];positivity
lemma self_power (hp : p.Prime) (i j : ℕ) :
    ‖self (p^i) (p^j)‖ ≤ (i+1:ℝ)^6 * (j+1:ℝ)^6 := by
  rw [self,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  apply (pow_le_pow_left₀ (norm_nonneg _) (active_power hp i j) 2).trans
  rw [mul_pow,← pow_mul,← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by decide)) (by positivity)
lemma cross_power (hp : p.Prime) (i j : ℕ) :
    ‖cross (p^i) (p^j)‖ ≤ (i+1:ℝ)^6 * (j+1:ℝ)^6 := by
  rw [cross,norm_mul,norm_conj]
  apply (mul_le_mul (active_power hp i j) (value_power hp j) (norm_nonneg _) (by positivity)).trans
  rw [mul_assoc,← pow_succ]
  exact mul_le_mul (pow_le_pow_right₀ (by linarith) (by decide))
    (pow_le_pow_right₀ (by linarith) (by decide)) (by positivity) (by positivity)
lemma self_mul : PairMul self := by
  intro d m e n hc
  simp [self,SecondOrder.active_mul hc,norm_mul,mul_pow]
lemma cross_mul : PairMul cross := by
  intro d m e n hc
  have ht := (hc.of_dvd_left (dvd_mul_left m d)).of_dvd_right (dvd_mul_left n e)
  rw [cross,cross,cross,SecondOrder.active_mul hc,value,value,value,
    norm_mult data.form ht,map_mul,mul_mul_mul_comm]
end GLPrime.Eisen.Higher.SecondLog
end
end

-- SecondLog.Arrays
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.SecondLog
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Real (log exp)
variable {A C : ℝ} {a b : ℕ → ℂ}
open GLPrime.Line.Series (current current_deriv excess selected selected_sum selected_bound bounded_sum bounded_abs)
open Complex
open Synthesis (power power_zero)
variable {W : ℕ → ℕ → ℂ}
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Voronoi hiding normalized
open OGP (Form normalized wt)
open GLPrime.Line.Series (norm_mult abs_power normalized_rec)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable {h i : ℕ}
structure Regular (a : ℕ → ℂ) (k : ℕ) : Prop extends Euler a 8192 where
  extension : ∃ R : ℂ → ℂ, (∀ t : ℝ, 3/8 < t → AnalyticAt ℂ R t) ∧
    ∀ s : ℂ, 2 < s.re → R s = (s-1)^k * LSeries a s
lemma weighted_self (hs : 2 < s.re) : weighted self s = SecondOrder.atom s := by
  have hn : s ≠ 0 := by intro h;norm_num [h] at hs
  funext i
  by_cases hi : i.1=0
  · rw [SecondOrder.atom_zero (by rw [hi,zero_mul])]
    simp [weighted,hi,power_zero]
  rw [weighted,self,power,LSeries.term_of_ne_zero' hn,Nat.cast_mul,natCast_mul_natCast_cpow,
    sq i.1,Nat.cast_mul,natCast_mul_natCast_cpow,SecondOrder.atom,SecondOrder.zterm,
    SecondOrder.zterm,two_mul,cpow_add _ _ (Nat.cast_ne_zero.mpr hi)]
  ring
lemma self_rules : PairRules self where
  one := by simp [self,active_one]
  mul := self_mul
  powers := fun hp => self_power hp
  clean := fun d m h => by simp [self,active,h]
  sum := fun _ hs => by rw [weighted_self hs];exact SecondOrder.atom_sum (by linarith)
theorem self_regular (hd : Wide) : Regular (pack self) 1 := by
  obtain ⟨F,hF,he⟩ := SecondOrder.analytic_continuation (Δ₀:=Δ₀)
  refine ⟨self_rules.euler hd,F,hF,fun s hs => ?_⟩
  have h : HasSum (weighted self s) (SecondOrder.diagonal s) := by
    rw [weighted_self hs]
    exact (SecondOrder.atom_sum (by linarith)).hasSum
  rw [he s (by linarith),LSeries,(pack_sum h).tsum_eq,pow_one]
def Trivial := Form data.L data.k 1 data.c
lemma cross_sum (ht : Trivial) (hk : data.k = 2*h) (hs : 2 < s.re) :
    HasSum (weighted cross s) (Synthesis.mixed (2*h) data.c s) := by
  unfold Trivial at ht
  rw [hk] at ht
  refine (Synthesis.mixed_hasSum ht hs.le).summable.hasSum.congr_fun ?_
  intro i
  rw [weighted,cross,value,hk,Synthesis.mixedTerm,mul_assoc]
lemma cross_rules (ht : Trivial) (hk : data.k = 2*h) : PairRules cross where
  one := by simp [cross,active_one,value_one]
  mul := cross_mul
  powers := fun hp => cross_power hp
  clean := fun d m h => by simp [cross,active,h]
  sum := fun _ hs => (cross_sum ht hk hs).summable
theorem cross_regular (hd : Wide) (ht : Trivial) (hk : data.k = 2*h) :
    Regular (pack cross) 0 := by
  have hf := ht
  unfold Trivial at hf
  rw [hk] at hf
  have hn : data.L ∣ base^2 := dvd_trans
    ((dvd_pow_self data.L (by decide : 2 ≠ 0)).trans base_level)
    (dvd_pow_self _ (by decide : 2 ≠ 0))
  obtain ⟨F,hF,he⟩ := Synthesis.analytic_continuation hk hf hn
  refine ⟨(cross_rules ht hk).euler hd,F,fun t ht => hF t ht,fun s hs => ?_⟩
  rw [he s hs,LSeries,(pack_sum (cross_sum ht hk hs)).tsum_eq,pow_zero,one_mul]
end GLPrime.Eisen.Higher.SecondLog
end
end

-- SecondLog.Singles
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.SecondLog
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Real (log exp)
variable {A C : ℝ} {a b : ℕ → ℂ}
open GLPrime.Line.Series (current current_deriv excess selected selected_sum selected_bound bounded_sum bounded_abs)
open Complex
open Synthesis (power power_zero)
variable {W : ℕ → ℕ → ℂ}
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Voronoi hiding normalized
open OGP (Form normalized wt)
open GLPrime.Line.Series (norm_mult abs_power normalized_rec)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable {h i : ℕ}
open GLPrime.Eisen.Higher.Additive (single single_eq)
def plain (n : ℕ) : ℂ := if n.Coprime base then 1 else 0
lemma plain_sum (hs : 1 < s.re) :
    HasSum (LSeries.term plain s) (SecondOrder.zeta s) := by
  have hn : s ≠ 0 := by intro h;norm_num [h] at hs
  refine (SecondOrder.clean_sum hs).congr_fun fun n => ?_
  rw [LSeries.term_of_ne_zero' hn,plain,SecondOrder.cleanZ,SecondOrder.zterm]
  split <;> simp
lemma sparse_clean (hd : Wide) (hp : p.Prime) (hl : (p:ℝ)<(4*8192)^4) (hj : 0 < j) :
    ¬(p^j).Coprime base := by
  rw [Nat.coprime_pow_left_iff hj,hp.coprime_iff_not_dvd]
  exact not_not.mpr (hd p hp hl)
lemma plain_euler (hd : Wide) : Euler plain 8192 where
  lower := by norm_num
  zero := ite_eq_right (fun h => (OffDiagonal.clean_pos h).false)
  one := by simp [plain]
  mult := fun m n _ => by simp only [plain,Nat.coprime_mul_iff_left];split_ifs <;> simp_all
  powers := fun p _ j => by
    rw [plain]
    split
    · rw [norm_one];exact one_le_pow₀ (by norm_num)
    · rw [norm_zero];positivity
  sparse := fun _ hp hl _ hj => ite_eq_right (sparse_clean hd hp hl hj)
  converges := fun s hs => (plain_sum (s:=s) (by linarith)).summable
theorem plain_regular (hd : Wide) : Regular plain 1 := by
  refine ⟨plain_euler hd,fun s => SecondOrder.missing s * SecondOrder.Z s,
    fun t ht => ?_,fun s hs => ?_⟩
  · have ha : AnalyticAt ℂ SecondOrder.Z t := by
      rw [analyticAt_iff_eventually_differentiableAt]
      filter_upwards [(isOpen_lt (continuous_const (y:=(0:ℝ))) continuous_re).eventually_mem
        (by rw [ofReal_re];linarith : 0 < (t:ℂ).re)] with z hz
      exact SecondOrder.Z_diff hz
    exact (SecondOrder.missing_diff.analyticAt _).mul ha
  have ht : 1 < s.re := by linarith
  have hn : s ≠ 1 := by intro he;norm_num [he] at hs
  dsimp only
  rw [LSeries,(plain_sum ht).tsum_eq,SecondOrder.Z_right ht,SecondOrder.zeta_eq hn,pow_one]
  ring
lemma single_extension : ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
    ∀ s : ℂ, 1 < s.re → HasSum (LSeries.term single s) (F s) := by
  obtain ⟨D,j,hD,he⟩ := Additive.single_character (Δ₀:=Δ₀)
  obtain ⟨F,h⟩ := (he 1 one_pos (fun _ => 1) (by simp)).congr
    (g:=single) (fun n _ => by rw [Additive.mark,mul_one])
  exact ⟨F,h.diff,h.right⟩
theorem single_regular (hd : Wide) : Regular single 0 := by
  obtain ⟨F,hF,he⟩ := single_extension (Δ₀:=Δ₀)
  refine ⟨⟨by norm_num,?_,?_,?_,?_,?_,fun s hs => (he s (by linarith)).summable⟩,
    F,fun t _ => hF.analyticAt _,fun s hs => ?_⟩
  · rw [single_eq,ite_eq_right (fun h => (OffDiagonal.clean_pos h).false)]
  · simp [single_eq,(Sym.coeff_mul 2).map_one]
  · intro m n hc
    simp only [single_eq,Nat.coprime_mul_iff_left,(Sym.coeff_mul 2).map_mul_of_coprime hc]
    split_ifs <;> simp_all
  · intro p hp j
    rw [single_eq]
    split
    · refine (Sym.coeff_bound ..).trans ?_
      simpa [Quartic.tauD,tau,Nat.divisors_prime_pow hp] using
        (GLPrime.Line.Series.tame_pow j).trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (4:ℝ) ≤ 8192) j)
    rw [norm_zero];positivity
  · intro p hp hl j hj
    rw [single_eq,ite_eq_right (sparse_clean hd hp hl hj)]
  rw [LSeries,(he s (by linarith)).tsum_eq,pow_zero,one_mul]
end GLPrime.Eisen.Higher.SecondLog
end
end

-- SecondLog.Primitive
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.SecondLog
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Real (log exp)
variable {A C : ℝ} {a b : ℕ → ℂ}
open GLPrime.Line.Series (current current_deriv excess selected selected_sum selected_bound bounded_sum bounded_abs)
open Complex
open Synthesis (power power_zero)
variable {W : ℕ → ℕ → ℂ}
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Voronoi hiding normalized
open OGP (Form normalized wt)
open GLPrime.Line.Series (norm_mult abs_power normalized_rec)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable {h i : ℕ}
open GLPrime.Eisen.Higher.Additive (single single_eq)
lemma level_dvd : data.L ∣ base :=
  (dvd_pow_self data.L (by decide : 2 ≠ 0)).trans base_level
lemma away (hp : p.Prime) (hc : p.Coprime base) : ¬p ∣ data.L :=
  hp.coprime_iff_not_dvd.mp (hc.of_dvd_right level_dvd)
lemma value_real (ht : Trivial) (hp : p.Prime) (hc : p.Coprime base) :
    conj (value p) = value p := by
  have hv := hc.of_dvd_right level_dvd
  have he := OGP.Model.self_dual ht hp hv
  rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hv),one_mul] at he
  rw [value,normalized,map_div₀,conj_ofReal,← he]
lemma value_sq (ht : Trivial) (hp : p.Prime) (hc : p.Coprime base) :
    value p ^ 2 = (wt data.k data.c p : ℂ) := by
  change _ = (↑(‖value p‖^2) : ℂ)
  rw [Complex.sq_norm,← mul_conj,value_real ht hp hc,sq]
lemma value_two (ht : Trivial) (hp : p.Prime) (hc : p.Coprime base) :
    value (p^2) = value p ^ 2 - 1 := by
  have he := normalized_rec ht hp 0
  rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr (hc.of_dvd_right level_dvd)),
    pow_zero,pow_one,one_mul] at he
  exact he.trans (by rw [← value_one,sq];rfl)
lemma active_right (n : ℕ) : active 1 n = single n := by
  rw [active,single_eq,one_pow,one_mul,Voronoi.symm,A_one]
lemma active_left (n : ℕ) : active n 1 = single n := by rw [Synthesis.active_symm,active_right]
lemma single_clean (hc : m.Coprime base) : single m = Adjoint.A data.k data.c m := by
  rw [Additive.single,Adjoint.mark,MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hc),mul_one]
lemma single_prime (hp : p.Prime) (hc : p.Coprime base) :
    single p = (wt data.k data.c p:ℂ)-1 := by
  rw [single_clean hc,Periodic.A_prime _ _ data.form hp];rfl
lemma single_value (ht : Trivial) (hp : p.Prime) (hc : p.Coprime base) :
    single p = value p^2 - 1 := by rw [single_prime hp hc,value_sq ht hp hc]
lemma single_two (hp : p.Prime) (hc : p.Coprime base) :
    single (p^2) = single p^2 - single p := by
  rw [single_clean (hc.pow_left 2),Periodic.A_two _ _ data.form hp,
    Periodic.a₂,ite_eq_right (away hp hc),single_clean hc,Periodic.A_prime _ _ data.form hp]
  ring
lemma single_real (hp : p.Prime) (hc : p.Coprime base) :
    conj (single p) = single p := by simp [single_prime hp hc]
lemma clean_single_zero (hc : ¬m.Coprime base) : single m = 0 :=
  (single_eq m).trans (ite_eq_right hc)
end GLPrime.Eisen.Higher.SecondLog
end
end

-- SecondLog.Record
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.SecondLog
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Real (log exp)
variable {A C : ℝ} {a b : ℕ → ℂ}
open GLPrime.Line.Series (current current_deriv excess selected selected_sum selected_bound bounded_sum bounded_abs)
open Complex
open Synthesis (power power_zero)
variable {W : ℕ → ℕ → ℂ}
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Voronoi hiding normalized
open OGP (Form normalized wt)
open GLPrime.Line.Series (norm_mult abs_power normalized_rec)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable {h i : ℕ}
open GLPrime.Eisen.Higher.Additive (single single_eq)
variable {c d : ℕ → ℂ}
def Bounded (a : ℕ → ℂ) := ∃ D : ℝ, ∀ n, ‖a n‖ ≤ D
structure Record (a : ℕ → ℂ) (k : ℕ) : Prop where
  bound : Bounded a
  extension : ∃ R : ℂ → ℂ, (∀ t : ℝ, 3/8 < t → AnalyticAt ℂ R t) ∧
    ∀ s : ℂ, 2 < s.re → R s = (s-1)^k * Complex.exp (LSeries a s)
lemma Bounded.add (ha : Bounded a) (hb : Bounded b) : Bounded (a+b) := by
  obtain ⟨D,hd⟩ := ha
  obtain ⟨C,hc⟩ := hb
  exact ⟨D+C,fun n => (norm_add_le ..).trans (add_le_add (hd n) (hc n))⟩
lemma Bounded.lift (ha : Bounded a) : Bounded (liftSquare a) := by
  obtain ⟨D,hd⟩ := ha
  refine ⟨D,fun n => ?_⟩
  rw [liftSquare]
  split
  · exact hd _
  · rw [norm_zero];exact (norm_nonneg _).trans (hd n)
lemma Bounded.series (ha : Bounded a) (hs : 1 < s.re) : LSeriesSummable a s :=
  bounded_sum ha.choose_spec hs
lemma Record.add (ha : Record a j) (hb : Record b k) : Record (a+b) (j+k) := by
  obtain ⟨F,hF,he⟩ := ha.extension
  obtain ⟨G,hG,hg⟩ := hb.extension
  refine ⟨ha.bound.add hb.bound,F*G,fun t ht => (hF t ht).mul (hG t ht),fun s hs => ?_⟩
  have hh : 1 < s.re := by linarith
  rw [Pi.mul_apply,he s hs,hg s hs,LSeries_add (ha.bound.series hh) (hb.bound.series hh),
    Complex.exp_add,pow_add,mul_mul_mul_comm]
def model (a : ℕ → ℂ) := selected a + liftSquare (selected (second a))
lemma Regular.select (ha : Regular a k) : Bounded (selected a) :=
  ⟨8192,selected_bound ha.pos.le (fun _ hp => ha.prime hp)⟩
lemma Regular.second (ha : Regular a k) : Bounded (selected (second a)) :=
  ⟨2*8192^2,selected_bound (by norm_num) (fun _ hp => ha.second_bound hp)⟩
lemma Regular.record (ha : Regular a k) : Record (model a) k := by
  obtain ⟨F,hF,he⟩ := ha.extension
  refine ⟨ha.select.add ha.second.lift,
    fun s => F s * Complex.exp (-remainder a s),fun t ht =>
      (hF t ht).mul (ha.rem_analytic (s:=t) ht).neg.cexp,fun s hs => ?_⟩
  have ht : 1 < s.re := by linarith
  dsimp only
  rw [he s hs,ha.expansion hs,mul_assoc,← Complex.exp_add,model,
    LSeries_add (ha.select.series ht) (ha.second.lift.series ht),lift_L,add_comm (remainder a s), add_neg_cancel_right]
end GLPrime.Eisen.Higher.SecondLog
end
end

-- SecondLog.Joint
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.SecondLog
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Real (log exp)
variable {A C : ℝ} {a b : ℕ → ℂ}
open GLPrime.Line.Series (current current_deriv excess selected selected_sum selected_bound bounded_sum bounded_abs)
open Complex
open Synthesis (power power_zero)
variable {W : ℕ → ℕ → ℂ}
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Voronoi hiding normalized
open OGP (Form normalized wt)
open GLPrime.Line.Series (norm_mult abs_power normalized_rec)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
variable {h i : ℕ}
open GLPrime.Eisen.Higher.Additive (single single_eq)
def combine (T : (ℕ → ℂ) → ℕ → ℂ) :=
  T plain + T single + T (pack self) + T (pack cross) + T (pack cross)
def linear := combine selected
def quadratic := combine (fun a => selected (second a))
def joint := combine model
lemma joint_eq : joint = linear + liftSquare quadratic := by
  funext n
  simp only [joint,linear,quadratic,combine,model,Pi.add_apply,liftSquare]
  split <;> ring
theorem joint_record (hd : Wide) (ht : Trivial) (hk : data.k = 2*h) : Record joint 2 := by
  have h₁ := (plain_regular hd).record.add (single_regular hd).record
  have h₂ := (cross_regular hd ht hk).record
  exact ((h₁.add (self_regular hd).record).add h₂).add h₂
lemma quadratic_bound (hd : Wide) (ht : Trivial) (hk : data.k = 2*h) : Bounded quadratic := by
  have h₁ := (plain_regular hd).second.add (single_regular hd).second
  have h₂ := (cross_regular hd ht hk).second
  exact ((h₁.add (self_regular hd).second).add h₂).add h₂
lemma self_single (hp : p.Prime) (hc : p.Coprime base) :
    pack self p = single p ^ 2 := by
  rw [pack_prime _ hp,self,active_right,Complex.sq_norm,← mul_conj,single_real hp hc,sq]
lemma self_square (hp : p.Prime) (hc : p.Coprime base) :
    pack self (p^2) = (single p ^ 2 - single p)^2 + single p ^ 2 := by
  rw [pack_square _ hp,self,self,active_left,active_right,Complex.sq_norm,Complex.sq_norm,
    ← mul_conj,← mul_conj,single_two hp hc,map_sub,map_pow,single_real hp hc,← sq,← sq]
lemma cross_single (ht : Trivial) (hp : p.Prime) (hc : p.Coprime base) :
    pack cross p = single p * value p := by
  rw [pack_prime _ hp,cross,active_right,value_real ht hp hc]
lemma cross_square (ht : Trivial) (hp : p.Prime) (hc : p.Coprime base) :
    pack cross (p^2) = (single p^2-single p) * single p + single p := by
  rw [pack_square _ hp,cross,cross,active_left,active_right,single_two hp hc,value_one,
    map_one,mul_one,value_two ht hp hc,← single_value ht hp hc,single_real hp hc]
lemma linear_zero (hp : ¬p.Prime) : linear p = 0 := by simp [linear,combine,selected,hp]
lemma quadratic_zero (hp : ¬p.Prime) : quadratic p = 0 := by simp [quadratic,combine,selected,hp]
lemma linear_bad (hp : p.Prime) (hc : ¬p.Coprime base) : linear p = 0 := by
  simp [linear,combine,selected,hp,plain,hc,pack_prime,clean_single_zero hc,cross,self,active_right]
lemma quadratic_bad (hp : p.Prime) (hc : ¬p.Coprime base) : quadratic p = 0 := by
  have h₂ := mt (Nat.coprime_pow_left_iff (by decide : 0 < 2) p base).mp hc
  simp [quadratic,combine,selected,hp,plain,hc,h₂,second,pack_prime _ hp,pack_square _ hp,
    clean_single_zero hc,clean_single_zero h₂,cross,self,active_right,active_left]
end GLPrime.Eisen.Higher.SecondLog
end
end

-- TwistLog.Series
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.TwistLog
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl (E Ray rayShift modShift)
open Packets
open SecondOrder (strip strip_open kernel laplace Tails bump bump_cont bump_tails
  weight weight_diff weight_ne zeta zeta_ne zeta_diff)
open Incline (Mark)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {f : ℕ} {ρ : DirichletCharacter ℂ f}
def amplitude (ρ : DirichletCharacter ℂ f) (p : Ray) :=
  Crossing.single ρ p * SecondOrder.amplitude p
def term (ρ : DirichletCharacter ℂ f) (s : ℂ) (p : Ray) :=
  amplitude ρ p * cexp ((1-s)*rayShift p)
def series (ρ : DirichletCharacter ℂ f) (s : ℂ) := ∑' p, term ρ s p
lemma amplitude_bound (ρ : DirichletCharacter ℂ f) (p : Ray) :
    ‖amplitude ρ p‖ ≤ ‖Weyl.factor p‖ := by
  rw [amplitude,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Crossing.single_bound _ _)).trans
    (SecondOrder.amplitude_bound _)
lemma term_val (ρ : DirichletCharacter ℂ f) (s : ℂ) (p : Ray) :
    term ρ s p = Crossing.single ρ p * SecondOrder.term s p :=
  mul_assoc .. 
lemma term_sum (ρ : DirichletCharacter ℂ f) (hs : 1 < s.re) : Summable (term ρ s) := by
  refine Summable.of_norm_bounded (SecondOrder.term_sum (Λ:=Λ) hs).norm (fun p => ?_)
  rw [term_val,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (Crossing.single_bound _ _)
lemma smoothed_eq (ρ : DirichletCharacter ℂ f) (x : ℝ) :
    Crossing.smoothed ρ x = ∑' p, amplitude ρ p * (rho (x-rayShift p):ℂ) := by
  apply tsum_congr
  intro p
  rw [Crossing.collect,Paired.onlyRays,amplitude,SecondOrder.amplitude]
  split <;> simp [E,mul_assoc]
end GLPrime.Eisen.Higher.TwistLog
end
end

-- TwistLog.Mellin
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.TwistLog
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth
open GLPrime.Smooth.Smoothed hiding kernel bump
open Weyl (E Ray rayShift modShift)
open Packets
open SecondOrder (strip strip_open kernel laplace Tails bump bump_cont bump_tails
  weight weight_diff weight_ne zeta zeta_ne zeta_diff)
open Incline (Mark)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {f : ℕ} {ρ : DirichletCharacter ℂ f}
open Weyl (damped damped_nn damp_sum damp)
variable (ρ)
def shifted (s : ℂ) (p : Weyl.Ray) (x : ℝ) := term ρ s p * kernel bump s (x-rayShift p)
theorem transform (s : ℂ) (x : ℝ) :
    kernel (Crossing.smoothed ρ) s x = ∑' p, shifted ρ s p x := by
  rw [kernel,smoothed_eq,← tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [shifted,term,kernel,bump,ofReal_sub,mul_sub,exp_sub]
  field_simp
theorem smooth_meas : AEStronglyMeasurable (Crossing.smoothed ρ) := by
  have he : (Crossing.smoothed ρ) = fun x => ∑' p, shifted ρ 1 p x := by
    funext x
    rw [← transform]
    simp [kernel]
  rw [he]
  refine AEStronglyMeasurable.tsum (fun p => Continuous.aestronglyMeasurable ?_)
  have hb := bump_cont
  unfold shifted kernel
  fun_prop
variable {s : ℂ}
theorem shifted_int (hs : s ∈ strip) (p : Weyl.Ray) : Integrable (shifted ρ s p) :=
  ((bump_tails.int hs).comp_sub_right _).const_mul _
theorem shifted_cost (hr : 1 < s.re) :
    Summable (fun p => ∫ x, ‖shifted ρ s p x‖) := by
  apply ((term_sum ρ hr).norm.mul_right (∫ x, ‖kernel bump s x‖)).congr
  intro p
  simp only [shifted,norm_mul,integral_const_mul]
  rw [integral_sub_right_eq_self (fun x => ‖kernel bump s x‖)]
theorem eval (s : ℂ) (p : Weyl.Ray) :
    (∫ x, shifted ρ s p x) = term ρ s p * weight s := by
  unfold shifted
  rw [integral_const_mul,integral_sub_right_eq_self]
  rfl
theorem mellin (hs : s ∈ strip) (hr : 1 < s.re) :
    laplace (Crossing.smoothed ρ) s = series ρ s * weight s := by
  simp only [laplace,transform]
  rw [← integral_tsum_of_summable_integral_norm (shifted_int ρ hs) (shifted_cost ρ hr)]
  simp only [eval,tsum_mul_right,series]
theorem small : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖(Crossing.smoothed ρ) x‖ ≤ C * Real.exp (2*x) := by
  obtain ⟨C,hc,hb⟩ := rho_decay 2
  have hh := damped_nn 2
  refine ⟨damped 2 * C,by positivity,fun x => ?_⟩
  rw [smoothed_eq,damped]
  apply tsum_of_norm_bounded (((damp_sum (show (0:ℝ)<2 by norm_num)).hasSum.mul_right C).mul_right _)
  intro p
  change ‖amplitude ρ p * (rho (x-rayShift p):ℂ)‖ ≤ _
  rw [norm_mul,Complex.norm_of_nonneg (rho_nn _)]
  apply (mul_le_mul (amplitude_bound ρ p) (hb _) (rho_nn _) (norm_nonneg _)).trans
  apply le_trans (b:=‖Weyl.factor p‖ * (C * Real.exp (-2*rayShift p+2*x)))
  · apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hc) (norm_nonneg _)
    linarith [neg_le_abs (x-rayShift p)]
  rw [damp,Real.exp_add]
  exact le_of_eq (by ring)
theorem tails [NeZero f] (hρ : Mark ρ) (hf : f ∣ base) : Tails (Crossing.smoothed ρ) := by
  obtain ⟨A,hA,h⟩ := small (Λ:=Λ) ρ
  obtain ⟨B,hB,h'⟩ := Tilt.decay hρ hf
  refine ⟨smooth_meas _, A+B, by positivity, fun x => ?_⟩
  split
  next hx =>
    exact (h' x hx.le).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (Real.exp_pos _).le)
  exact (h x).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (Real.exp_pos _).le)
end GLPrime.Eisen.Higher.TwistLog
end
end

-- TwistLog.Split
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.TwistLog
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl (E Ray rayShift modShift)
open Packets
open SecondOrder (strip strip_open kernel laplace Tails bump bump_cont bump_tails
  weight weight_diff weight_ne zeta zeta_ne zeta_diff)
open Incline (Mark)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {f : ℕ} {ρ : DirichletCharacter ℂ f}
open DirichletCharacter
open SecondOrder (cleanZ clean_sum prod_sum s31 s3)
def atom (ρ : DirichletCharacter ℂ f) (s : ℂ) (p : ℕ × ℕ) :=
  ρ p.2 * SecondOrder.atom s p
def diagonal (ρ : DirichletCharacter ℂ f) (s : ℂ) := ∑' p, atom ρ s p
lemma atom_sum (ρ : DirichletCharacter ℂ f) (hs : 1 < s.re) : Summable (atom ρ s) :=
  Summable.of_norm_bounded (SecondOrder.atom_sum (Λ:=Λ) hs).norm fun p => by
    rw [atom,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ρ.norm_le_one _)
lemma clean_twist (ρ : DirichletCharacter ℂ f) (hf : f ∣ base)
    (hs : 1 < s.re) : HasSum (fun n : ℕ => ρ n * cleanZ s n) ((ρ.changeLevel hf).LFunction s) := by
  have ht : Summable (fun n : ℕ => ρ n * cleanZ s n) :=
    Summable.of_norm_bounded (clean_sum (Λ:=Λ) hs).summable.norm (fun n => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (ρ.norm_le_one _))
  rw [LFunction_eq_LSeries _ hs,LSeries]
  convert ht.hasSum using 1
  refine tsum_congr fun n => ?_
  by_cases hn : n=0
  · simp [hn,cleanZ,SecondOrder.zterm_zero (zero_lt_one.trans hs)]
  rw [LSeries.term_of_ne_zero hn]
  by_cases hc : n.Coprime base
  · have hu : ρ.changeLevel hf n = ρ n := by
      simpa using changeLevel_eq_cast_of_dvd' ρ hf hc.isCoprime
    rw [cleanZ,ite_eq_left hc,hu,SecondOrder.zterm,mul_one_div]
  rw [cleanZ,ite_eq_right hc,MulChar.map_nonunit _
    (mt (ZMod.isUnit_iff_coprime n _).mp hc),zero_div,mul_zero]
theorem global_split (ρ : DirichletCharacter ℂ f) (hf : f ∣ base) (hs : 1 < s.re) :
    series ρ s = (ρ.changeLevel hf).LFunction (3*s-1) * (zeta (3*s) * diagonal ρ s) := by
  have hr := prod_sum (clean_twist ρ hf (s31 hs))
    (prod_sum (clean_sum (Λ:=Λ) (s3 hs)) (atom_sum (Λ:=Λ) ρ hs).hasSum)
  refine (term_sum ρ hs).hasSum.unique (hr.congr_fun ?_)
  rintro ⟨b,c,d,m⟩
  simp only [term_val,Crossing.single,SecondOrder.separate hs,atom]
  ring
end GLPrime.Eisen.Higher.TwistLog
end
end

-- TwistLog.Continue
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.TwistLog
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl (E Ray rayShift modShift)
open Packets
open SecondOrder (strip strip_open kernel laplace Tails bump bump_cont bump_tails
  weight weight_diff weight_ne zeta zeta_ne zeta_diff)
open Incline (Mark)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {f : ℕ} {ρ : DirichletCharacter ℂ f}
open DirichletCharacter
open SecondOrder (cleanZ clean_sum prod_sum s31 s3)
def divisor (s : ℂ) := zeta (3*s) * weight s
lemma divisor_ne {t : ℝ} (ht : (t:ℂ) ∈ strip) : divisor t ≠ 0 :=
  mul_ne_zero (zeta_ne (by simp; linarith [show 3/8 < t from ht.1])) (weight_ne ht)
lemma divisor_diff (h : s ∈ strip) : DifferentiableAt ℂ divisor s := by
  have hh : 1 < (3*s).re := by simp;linarith [h.1]
  exact ((zeta_diff hh).comp s (show DifferentiableAt ℂ (fun z => 3*z) s by fun_prop)).mul
        (weight_diff h)
def scalar (ρ : DirichletCharacter ℂ f) (hf : f ∣ base) (s : ℂ) :=
  (ρ.changeLevel hf).LFunction (3*s-1)
lemma scalar_diff (hρ : Mark ρ) (hf : f ∣ base) (s : ℂ) :
    DifferentiableAt ℂ (scalar ρ hf) s := by
  have hn : ρ.changeLevel hf ≠ 1 :=
    fun h => hρ.nontrivial (changeLevel_injective _ (h.trans (map_one _).symm))
  exact DifferentiableAt.comp (f:=fun z : ℂ => 3*z-1) s
    ((ρ.changeLevel hf).differentiableAt_LFunction _ (.inr hn)) (by fun_prop)
def joined (ρ : DirichletCharacter ℂ f) (hf : f ∣ base) (s : ℂ) :=
  if 1 < s.re then scalar ρ hf s * diagonal ρ s
    else laplace (Crossing.smoothed ρ) s / divisor s
lemma joined_strip (hf : f ∣ base) (hs : s ∈ strip)
    (hn : divisor s ≠ 0) (ρ : DirichletCharacter ℂ f) :
    joined ρ hf s = laplace (Crossing.smoothed ρ) s / divisor s := by
  rw [joined]
  split
  next hr =>
    rw [eq_div_iff hn,mellin ρ hs hr,global_split ρ hf hr,scalar,divisor]
    ring
  rfl
lemma diagonal_right (ρ : DirichletCharacter ℂ f) (hs : 1 < s.re) :
    AnalyticAt ℂ (diagonal ρ) s := by
  obtain ⟨t,ht,ht'⟩ := exists_between hs
  have ho : IsOpen {z : ℂ | t < z.re} := isOpen_lt continuous_const continuous_re
  refine (Complex.differentiableOn_tsum_of_summable_norm
    (F:=fun p z => atom ρ z p) (atom_sum (Λ:=Λ) (s:=t) ρ ht).norm ?_ ho
    (fun p z hz => ?_)).analyticAt (ho.mem_nhds ht')
  · intro p
    simp_rw [atom,SecondOrder.atom_eq]
    fun_prop
  rw [atom,atom,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (SecondOrder.atom_bound p (le_of_lt hz)) (norm_nonneg _)
theorem joined_analytic [NeZero f] (hρ : Mark ρ) (hf : f ∣ base) {t : ℝ} (ht : 3/8 < t) :
    AnalyticAt ℂ (joined ρ hf) t := by
  by_cases h : 1 < (t:ℂ).re
  · have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
    have hd : Differentiable ℂ (scalar ρ hf) := scalar_diff hρ hf
    refine ((hd.analyticAt _).mul (diagonal_right ρ h)).congr ?_
    filter_upwards [ho.mem_nhds h] with w hw
    simp [joined,show 1 < w.re from hw]
  have hu : (t:ℂ) ∈ strip := ⟨ht,by linarith⟩
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [strip_open.eventually_mem hu,
    (divisor_diff hu).continuousAt.eventually_ne (divisor_ne hu)] with z hz hn
  have hg := divisor_diff hz
  apply (((tails ρ hρ hf).diff hz).div hg hn).congr_of_eventuallyEq
  filter_upwards [strip_open.eventually_mem hz,hg.continuousAt.eventually_ne hn] with w hw hn'
  exact joined_strip hf hw hn' ρ
end GLPrime.Eisen.Higher.TwistLog
end
end

-- TwistLog.Euler
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.TwistLog
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl (E Ray rayShift modShift)
open Packets
open SecondOrder (strip strip_open kernel laplace Tails bump bump_cont bump_tails
  weight weight_diff weight_ne zeta zeta_ne zeta_diff)
open Incline (Mark)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {f : ℕ} {ρ : DirichletCharacter ℂ f}
open DirichletCharacter
open SecondOrder (cleanZ clean_sum prod_sum s31 s3)
open SecondLog (Wide Bounded PairRules weighted self self_rules self_power self_mul weighted_self
  Euler pack pack_sum pack_prime pack_square self_single self_square liftSquare model remainder second)
open GLPrime.Line.Series (selected selected_bound)
open Additive (single)
def array (ρ : DirichletCharacter ℂ f) (d m : ℕ) := ρ m * self d m
def packed (ρ : DirichletCharacter ℂ f) := pack (array ρ)
lemma weighted_array (ρ : DirichletCharacter ℂ f) (hs : 2 < s.re) :
    SecondLog.weighted (array ρ) s = atom ρ s := by
  funext p
  rw [atom,← weighted_self hs,SecondLog.weighted,SecondLog.weighted,array]
  ring
lemma rules (ρ : DirichletCharacter ℂ f) : PairRules (array ρ) where
  one := by rw [array,Nat.cast_one,map_one,self_rules.one,one_mul]
  mul := by
    intro d m e n h
    simp only [array,self_mul h,Nat.cast_mul,map_mul]
    ring
  powers := by
    intro p hp i j
    rw [array,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ρ.norm_le_one _)).trans (self_power hp i j)
  clean := fun d m h => by rw [array,self_rules.clean d m h,mul_zero]
  sum := fun s hs => by rw [weighted_array ρ hs];exact atom_sum _ (by linarith)
lemma diagonal_eval (ρ : DirichletCharacter ℂ f) (hs : 2 < s.re) :
    diagonal ρ s = LSeries (packed ρ) s := by
  have h : HasSum (SecondLog.weighted (array ρ) s) (diagonal ρ s) := by
    rw [weighted_array ρ hs]
    exact (atom_sum ρ (by linarith)).hasSum
  exact (pack_sum h).tsum_eq.symm
lemma packed_euler (hd : Wide) (ρ : DirichletCharacter ℂ f) : Euler (packed ρ) 8192 :=
  (rules ρ).euler hd
lemma logarithm_bound {a : ℕ → ℂ} (h : Euler a 8192) : SecondLog.Bounded (model a) := by
  have h₁ : SecondLog.Bounded (selected a) :=
    ⟨8192,selected_bound h.pos.le (fun _ hp => h.prime hp)⟩
  have h₂ : SecondLog.Bounded (selected (second a)) :=
    ⟨2*8192^2,selected_bound (by norm_num) (fun _ hp => h.second_bound hp)⟩
  exact h₁.add h₂.lift
lemma exp_model {a : ℕ → ℂ} (h : Euler a 8192) (hs : 2 < s.re) :
    LSeries a s * cexp (-remainder a s) = cexp (LSeries (model a) s) := by
  have ht : 1 < s.re := by linarith
  have h₁ : SecondLog.Bounded (selected a) :=
    ⟨8192,selected_bound h.pos.le (fun _ hp => h.prime hp)⟩
  have h₂ : SecondLog.Bounded (selected (second a)) :=
    ⟨2*8192^2,selected_bound (by norm_num) (fun _ hp => h.second_bound hp)⟩
  rw [h.expansion hs,← exp_add,model,LSeries_add (h₁.series ht) (h₂.lift.series ht),
    SecondLog.lift_L,add_comm (remainder a s),add_neg_cancel_right]
end GLPrime.Eisen.Higher.TwistLog
end
end

-- TwistLog.Model
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.TwistLog
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl (E Ray rayShift modShift)
open Packets
open SecondOrder (strip strip_open kernel laplace Tails bump bump_cont bump_tails
  weight weight_diff weight_ne zeta zeta_ne zeta_diff)
open Incline (Mark)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {f : ℕ} {ρ : DirichletCharacter ℂ f}
open DirichletCharacter
open SecondOrder (cleanZ clean_sum prod_sum s31 s3)
open SecondLog (Wide Bounded PairRules weighted self self_rules self_power self_mul weighted_self
  Euler pack pack_sum pack_prime pack_square self_single self_square liftSquare model remainder second)
open GLPrime.Line.Series (selected selected_bound)
open GLPrime.Eisen.Higher.Additive (single)
open SecondLog (clean_single_zero active_right active_left single_prime)
def first := selected (pack self)
def square := selected (second (pack self))
def source (ρ : DirichletCharacter ℂ f) (p : ℕ) := ρ p * first p
def signal (ρ : DirichletCharacter ℂ f) := source ρ + liftSquare square
lemma first_bad (hc : ¬p.Coprime base) : first p = 0 := by
  by_cases hp : p.Prime
  · simp [first,selected,hp,pack_prime _ hp,self,active_right,clean_single_zero hc]
  simp [first,selected,hp]
lemma square_bad (hc : ¬p.Coprime base) : square p = 0 := by
  have h₂ := mt (Nat.coprime_pow_left_iff (by decide : 0 < 2) p base).mp hc
  by_cases hp : p.Prime
  · simp [square,selected,hp,second,pack_prime _ hp,pack_square _ hp,self,active_right,active_left,
      clean_single_zero hc,clean_single_zero h₂]
  simp [square,selected,hp]
lemma first_value (hp : p.Prime) (hc : p.Coprime base) :
    first p = ((OGP.wt data.k data.c p:ℂ)-1)^2 := by
  rw [first,selected,ite_eq_left hp,self_single hp hc,single_prime hp hc]
lemma square_value (hp : p.Prime) (hc : p.Coprime base) :
    square p = (((OGP.wt data.k data.c p:ℂ)-1)*((OGP.wt data.k data.c p:ℂ)-3))^2/2 := by
  rw [square,selected,ite_eq_left hp,second,self_single hp hc,self_square hp hc,single_prime hp hc]
  ring
lemma source_eq (ρ : DirichletCharacter ℂ f) : source ρ = selected (packed ρ) := by
  funext n
  by_cases hn : n.Prime <;> simp [source,first,selected,hn,packed,pack_prime,array]
lemma square_eq (hρ : Mark ρ) (hf : f ∣ base) : square = selected (second (packed ρ)) := by
  funext p
  by_cases hp : p.Prime
  case neg => simp [square,selected,hp]
  by_cases hc : p.Coprime base
  · have he := hρ.square ((ZMod.isUnit_iff_coprime _ _).mpr (hc.of_dvd_right hf))
    simp only [square,selected,ite_eq_left hp,second,packed,pack_prime _ hp,
      pack_square _ hp,array,Nat.cast_pow,map_pow,mul_pow,Nat.cast_one,map_one,he,one_mul]
  have h₂ := mt (Nat.coprime_pow_left_iff (by decide : 0 < 2) p base).mp hc
  simp [square_bad hc,selected,hp,second,packed,pack_prime _ hp,pack_square _ hp,array,self,
    active_right,active_left,clean_single_zero hc,clean_single_zero h₂]
theorem signal_eq (hρ : Mark ρ) (hf : f ∣ base) : signal ρ = model (packed ρ) := by
  rw [signal,source_eq,square_eq hρ hf,model]
theorem signal_one : signal (1 : DirichletCharacter ℂ 1) = model (pack self) := by
  have h (n : ℕ) : (1 : DirichletCharacter ℂ 1) n = 1 :=
    MulChar.one_apply ((ZMod.isUnit_iff_coprime n 1).mpr (Nat.coprime_one_right _))
  funext n
  simp [signal,source,h,model,first,square]
end GLPrime.Eisen.Higher.TwistLog
end
end

end Ogp01AnglesTypicalProof
