import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.AnglesBook003Local
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Conjectures.Goldbach.Ogp01AnglesFixed.Book004PrimeMass, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
namespace Ogp01AnglesFixedProof

-- Rms.Minor
section
noncomputable section
open Finset Filter OGP.Grid OGP.Model MaassReduction HolShift
open scoped Real Classical ComplexConjugate
open Real (exp log)
namespace GLPrime.Circle
variable {p M : ℕ} {α X T : ℝ} {g : ℕ → ℂ}
structure Large (X : ℝ) : Prop where
  base : 2 ≤ X
  height : 200 ≤ log X
  window : log X ^ (24:ℕ) ≤ floorW X
  wide : floorW X ≤ ceilingZ X
  gap : ceilingZ X ^ (4:ℕ) < X
lemma large : ∀ᶠ X : ℝ in atTop, Large X := by
  filter_upwards [eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 200,
    center_grow.eventually_ge_atTop 24,Edge.large_z] with X hx hl hy hw
  change 24 ≤ log (log X) at hy
  have hx₀ : 0 < X := by linarith
  have hl₀ : 0 < log X := by linarith
  refine ⟨hx,hl,?_,hw,?_⟩
  · rw [← Real.rpow_natCast,Real.rpow_def_of_pos hl₀,floorW]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  · rw [ceilingZ,← Real.exp_nat_mul]
    refine lt_of_lt_of_eq (Real.exp_lt_exp.mpr ?_) (Real.exp_log hx₀)
    rw [← mul_div_assoc,div_lt_iff₀ (sq_pos_of_pos (by linarith : 0 < log (log X)))]
    push_cast
    nlinarith only [mul_lt_mul_of_pos_left (by nlinarith only [hy] :
      4 < log (log X) ^ 2) hl₀]
namespace Large
lemma pos (h : Large X) : 0 < X := by linarith [h.base]
lemma lp (h : Large X) : 0 < log X := by linarith [h.height]
lemma lo (h : Large X) : 1 ≤ log X := by linarith [h.height]
lemma XH (h : Large X) : X ≤ (extent X:ℝ) := (ext_bounds (by linarith [h.base] : 1 ≤ X)).1
lemma HX (h : Large X) : (extent X:ℝ) ≤ 2*X := (ext_bounds (by linarith [h.base] : 1 ≤ X)).2
end Large
end GLPrime.Circle
end
end

-- Rms.Rest
section
noncomputable section
open Finset Filter OGP.Model MaassReduction HolShift HolShift.Sieve
open scoped Real Classical
open Real (log)
namespace GLPrime.Circle
variable {N p h m : ℕ} {g : ℕ → ℂ} {X : ℝ}
def coeff (θ : ℕ → ℝ) (m p : ℕ) := (log p:ℂ) * U m (θ p)
lemma coeff_le (θ : ℕ → ℝ) (m : ℕ) (hp : p.Prime) :
    ‖coeff θ m p‖ ≤ ((m:ℝ)+1)*log p := by
  have hl : 0 ≤ log p := Real.log_nonneg (by exact_mod_cast hp.one_le)
  rw [coeff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl,mul_comm]
  exact mul_le_mul_of_nonneg_right (U_norm _ _) hl
lemma coeff_X (θ : ℕ → ℝ) (m : ℕ) (hx : Large X) (hp : p ∈ good N X) :
    ‖coeff θ m p‖ ≤ ((m:ℝ)+1)*log X := by
  obtain ⟨hr,_,ha⟩ := (mem_good hx.pos.le).mp hp
  exact (coeff_le θ m hr).trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (Nat.cast_pos.mpr hr.pos) ha) (by positivity))
end GLPrime.Circle
end
end

-- Rms.Major
section
noncomputable section
open Finset Filter OGP.Grid OGP.Model OGP.Gain.Pairs HolShift
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Circle
variable {N p H M m q : ℕ} {S : Finset ℕ} {f : ℕ → ℂ} {X T E β α : ℝ}
def OnProgressions (N : ℕ) (f : ℕ → ℂ) (X T E : ℝ) : Prop :=
  ∀ q : ℕ, 0 < q → (q:ℝ) ≤ T → ∀ b < q, ∀ H ≤ ⌊X⌋₊,
    ‖∑ p ∈ (good N H).filter (fun p => p % q=b), f p‖ ≤ E
lemma good_floor (N : ℕ) (X : ℝ) : good N (⌊X⌋₊:ℝ) = good N X := by simp [good]
end GLPrime.Circle
end
end

-- Rms.Bound
section
noncomputable section
open Finset Filter OGP OGP.Gain.Pairs OGP.Model MaassReduction HolShift
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Circle
variable {N p h m : ℕ} {g : ℕ → ℂ} {θ : ℕ → ℝ} {X : ℝ}
lemma total_bound : ∀ᶠ X : ℝ in atTop, ∀ N : ℕ, (∑ p ∈ good N X, logwt p) ≤ 2*X := by
  filter_upwards [eventually_ge_atTop (0:ℝ),tendsto_nat_floor_atTop.eventually
    (Prime.pnt (by norm_num : (0:ℝ) < 1))] with X hx hp N
  rw [← good_floor]
  exact (good_le N _).trans (by linarith only [(abs_le.mp hp).2,Nat.floor_le hx])
end GLPrime.Circle
end
end

-- AngleLaw.Pulse
section
noncomputable section
open Finset Filter MeasureTheory OGP.CL
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law
variable {u t v D : ℝ} {z a b : ℂ} {S : Finset ℕ} {w : ℕ → ℂ} {F : ℕ → ℕ}
def cf (S : Finset ℕ) (w : ℕ → ℂ) (F : ℕ → ℕ) (z : ℂ) := ∑ p ∈ S, w p*z^F p
def atom (S : Finset ℕ) (w : ℕ → ℂ) (F : ℕ → ℕ) (j : ℤ) :=
  ∑ p ∈ S.filter (fun n => (F n:ℤ) = j), w p
def gauss (v : ℝ) (j : ℤ) := exp (-((j:ℝ)-v)^2/(2*v)) / √(2*π*v)
def poisson (v : ℝ) (z : ℂ) := Complex.exp ((z-1)*v)
def damp (v : ℝ) (z : ℂ) := exp ((z.re-1)*v)
def budget (v : ℝ) (z : ℂ) := ‖z-1‖*damp (v/2) z + 1/v
def Pulse (S : Finset ℕ) (w : ℕ → ℂ) (F : ℕ → ℕ) (v D : ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → ‖cf S w F z - poisson v z‖ ≤ D * budget v z
lemma bernorm (z : ℂ) (v : ℝ) : ‖poisson v z‖ = damp v z := by
  simp [poisson,damp,Complex.norm_exp,Complex.mul_re]
lemma real_le_one (hz : ‖z‖ = 1) : z.re ≤ 1 := (Complex.re_le_norm _).trans hz.le
lemma damp_mono (hz : ‖z‖ = 1) {u v : ℝ} (h : v ≤ u) : damp u z ≤ damp v z :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (sub_nonpos.mpr (real_le_one hz)))
lemma damp_nn (v : ℝ) (z : ℂ) : 0 ≤ damp v z := (Real.exp_pos _).le
def decay (t : ℝ) := exp (-(1/32:ℝ) * t^2)
lemma decay_nn (t : ℝ) : 0 ≤ decay t := (Real.exp_pos _).le
lemma normal_decay (t : ℝ) : normal t ≤ decay t :=
  Real.exp_le_exp.mpr (by linarith [sq_nonneg t])
lemma exp_difference {B : ℝ} (ha : ‖Complex.exp a‖ ≤ B) (hb : ‖Complex.exp b‖ ≤ B) :
    ‖Complex.exp a-Complex.exp b‖ ≤ 2 * ‖a-b‖ * B := by
  have hB := (norm_nonneg _).trans hb
  rcases le_total ‖a-b‖ 1 with h|h
  · have he : Complex.exp a-Complex.exp b = (Complex.exp (a-b)-1)*Complex.exp b := by
      rw [sub_mul,one_mul,← Complex.exp_add,sub_add_cancel]
    rw [he,norm_mul]
    exact mul_le_mul (Complex.norm_exp_sub_one_le h) hb (norm_nonneg _) (by positivity)
  refine (norm_sub_le _ _).trans ((add_le_add ha hb).trans ?_)
  nlinarith only [mul_le_mul_of_nonneg_right h hB]
lemma cosine_top (ht : |t| ≤ π) : Real.cos t ≤ 1-t^2/16 := by
  refine (Real.cos_le_one_sub_mul_cos_sq ht).trans (sub_le_sub_left ?_ 1)
  have hp : π^2 < 16 := by nlinarith [Real.pi_lt_four,Real.pi_pos]
  field_simp
  nlinarith only [hp,mul_le_mul_of_nonneg_right hp.le (sq_nonneg t),sq_nonneg t]
lemma scaled_decay (ht : |u| ≤ π) (hv : 0 < v) :
    damp (v/2) (unit u) ≤ decay (u*√v) := by
  rw [damp,decay,unit,Complex.exp_ofReal_mul_I_re,mul_pow,Real.sq_sqrt hv.le]
  exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right (cosine_top ht) hv.le])
lemma unit_gap (t : ℝ) : ‖unit t - 1‖ ≤ |t| := by
  rw [unit,mul_comm,← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le
lemma rescale_exp (hu : |u| ≤ π) (hv : 0 < v) :
    ‖unit (-u*v) * poisson v (unit u) - (normal (u*√v):ℂ)‖ ≤
    2 * (|u| * (u*√v)^2 * exp π) * decay (u*√v) := by
  have he : ‖Complex.exp (logPhi u v)‖ ≤ decay (u*√v) := by
    rw [← logPhi_eq,norm_mul,unit_norm,one_mul]
    rw [show ‖Complex.exp ((unit u - 1) * (v:ℂ))‖ = _ from bernorm _ _]
    exact (damp_mono (unit_norm _) (by linarith : v/2 ≤ v)).trans (scaled_decay hu hv)
  have hn : ‖Complex.exp (Complex.ofReal (-((u*√v)^2/2)))‖ ≤ decay (u*√v) := by
    rw [← Complex.ofReal_exp,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact normal_decay _
  rw [poisson,logPhi_eq,normal,Complex.ofReal_exp]
  exact (exp_difference he hn).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((logPhi_error hv.le u).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) (by positivity))) (by norm_num))
      (decay_nn _))
def majorant (D t : ℝ) :=
  ((D+1)*|t| + (2*exp π)*|t|^3) * decay t
lemma majorant_integrable (D : ℝ) : Integrable (majorant D) := by
  have ht (n : ℕ) : Integrable (fun t : ℝ => |t|^n * decay t) := by
    have hh := (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/32)
      (by linarith [Nat.cast_nonneg (α:=ℝ) n] : -1 < (n:ℝ))).abs
    simp only [Real.rpow_natCast,abs_mul,abs_pow,abs_of_pos (Real.exp_pos _)] at hh
    exact hh
  have h₁ := ht 1
  simp only [pow_one] at h₁
  have ee : majorant D = fun t => (D+1)*(|t| *decay t) +
      (2*exp π)*(|t|^3 * decay t) := by funext t;unfold majorant;ring
  rw [ee]
  exact (h₁.const_mul (D+1)).add ((ht 3).const_mul (2*exp π))
lemma majorant_nn (hd : 0 ≤ D) (t : ℝ) : 0 ≤ majorant D t := by
  unfold majorant decay
  positivity
def region (v : ℝ) := Set.Ioc (-(π*√v)) (π*√v)
def localChar (S : Finset ℕ) (w : ℕ → ℂ) (F : ℕ → ℕ) (v t : ℝ) :=
  unit (-(t/√v)*v) * cf S w F (unit (t/√v))
def extended (S : Finset ℕ) (w : ℕ → ℂ) (F : ℕ → ℕ) (v : ℝ) :=
  (region v).indicator (localChar S w F v)
lemma on_period (hv : 0 < v) (ht : t ∈ region v) :
    |t/√v| ≤ π := by
  rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _),div_le_iff₀ (Real.sqrt_pos.mpr hv)]
  exact abs_le.mpr ⟨ht.1.le,ht.2⟩
lemma Pulse.inside (h : Pulse S w F v D) (hv : 0 < v) (hd : 0 ≤ D)
    (ht : t ∈ region v) :
    ‖localChar S w F v t - (normal t:ℂ)‖ ≤ majorant D t / √v + D/v := by
  let u := t/√v
  have hu : |u| ≤ π := on_period hv ht
  have he : u*√v = t := div_mul_cancel₀ _ (Real.sqrt_pos.mpr hv).ne'
  have hb := rescale_exp hu hv
  have hc := scaled_decay hu hv
  rw [he] at hb hc
  refine (norm_sub_le_norm_sub_add_norm_sub _ (unit (-u*v)*poisson v (unit u)) _).trans
    ((add_le_add (b:=D*(|u| * decay t + 1/v)) ?_ hb).trans ?_)
  · unfold localChar
    change ‖unit (-u*v) * cf S w F (unit u) - unit (-u*v) * poisson v (unit u)‖ ≤ _
    rw [← mul_sub, norm_mul,unit_norm,one_mul]
    exact (h _ (unit_norm _)).trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul (unit_gap u) hc (damp_nn _ _) (abs_nonneg _)) le_rfl) hd)
  · have hv' := Real.sqrt_pos.mpr hv
    unfold u majorant
    rw [abs_div,abs_of_pos hv',show |t|^3 = |t| *t^2 by rw [pow_succ',sq_abs]]
    have hn := mul_nonneg (abs_nonneg t) (decay_nn t)
    field_simp
    nlinarith only [mul_nonneg hv.le hn,mul_nonneg hv'.le hn,hn]
lemma outside (hv : 0 < v) (hd : 0 ≤ D) (ht : t ∉ region v) :
    normal t ≤ majorant D t / √v := by
  have hh : √v ≤ |t| := by
    by_contra! hc
    have hs : |t| < π*√v := hc.trans_le (le_mul_of_one_le_left (Real.sqrt_nonneg _)
      (by linarith [Real.pi_gt_three]))
    exact ht ⟨(abs_lt.mp hs).1,(abs_lt.mp hs).2.le⟩
  refine (normal_decay _).trans ?_
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hv),mul_comm,majorant]
  exact mul_le_mul_of_nonneg_right
    ((hh.trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith : 1 ≤ D+1))).trans
      (le_add_of_nonneg_right (by positivity))) (decay_nn _)
end GLPrime.Law
end
end

-- AngleLaw.Invert
section
noncomputable section
open Finset Filter MeasureTheory OGP.CL
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law
variable {v D : ℝ} {S : Finset ℕ} {w : ℕ → ℂ} {F : ℕ → ℕ}
lemma cf_continuous (S : Finset ℕ) (w : ℕ → ℂ) (F : ℕ → ℕ) :
    Continuous (fun t => cf S w F (unit t)) := by
  exact continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_unit.pow _)
lemma local_continuous (S : Finset ℕ) (w : ℕ → ℂ) (F : ℕ → ℕ) (v : ℝ) :
    Continuous (localChar S w F v) := by
  unfold localChar
  exact (continuous_unit.comp (by fun_prop : Continuous fun t : ℝ => -(t/√v)*v)).mul
    ((cf_continuous S w F).comp (continuous_id.div_const _))
lemma separate (S : Finset ℕ) (w : ℕ → ℂ) (F : ℕ → ℕ) (v t : ℝ) (j : ℤ) :
    dualPhase v j t * localChar S w F v t =
    ∑ p ∈ S, w p * unit (t/√v*((F p:ℝ)-j)) := by
  rw [localChar,cf,mul_sum,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_left_comm _ (w p),mul_left_comm _ (w p)]
  change w p * (dualPhase v j t * centered (t/√v) v (F p)) = _
  rw [center_eq,dualPhase,← unit_add]
  congr 2
  ring
lemma coefficient_id (S : Finset ℕ) (w : ℕ → ℂ) (F : ℕ → ℕ) (hv : 0 < v) (j : ℤ) :
    (∫ t in -(π*√v)..π*√v, dualPhase v j t * localChar S w F v t) =
    (↑(2*π*√v):ℂ)*atom S w F j := by
  simp_rw [separate]
  let f (p : ℕ) (t : ℝ) := w p * unit (t/√v*((F p:ℝ)-j))
  have hc (p : ℕ) : Continuous (f p) :=
    continuous_const.mul (continuous_unit.comp
      (by fun_prop : Continuous (fun t => t/√v*((F p:ℝ)-j))))
  rw [intervalIntegral.integral_finsetSum (f:=f) (s:=S)
    (fun p _ => (hc p).intervalIntegrable _ _),atom,sum_filter,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  unfold f
  rw [intervalIntegral.integral_const_mul,orthogonal (Real.sqrt_pos.mpr hv)]
  split <;> simp [mul_comm]
lemma integral_atom (S : Finset ℕ) (w : ℕ → ℂ) (F : ℕ → ℕ) (hv : 0 < v) (j : ℤ) :
    (∫ t : ℝ, dualPhase v j t * extended S w F v t) = (↑(2*π*√v):ℂ)*atom S w F j := by
  have he (t : ℝ) : dualPhase v j t * extended S w F v t =
      (region v).indicator (fun u => dualPhase v j u * localChar S w F v u) t := by
    by_cases ht : t ∈ region v <;> simp [extended,ht]
  simp_rw [he]
  rw [region,integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le
    (neg_le_self (by positivity))]
  exact coefficient_id S w F hv j
lemma gauss_normalization (hv : 0 < v) (j : ℤ) :
    2*π*√v*gauss v j = √(2*π)*exp (-((j:ℝ)-v)^2/(2*v)) := by
  rw [gauss,Real.sqrt_mul (by positivity)]
  field_simp
  rw [Real.sq_sqrt (by positivity)]
lemma integral_gauss (hv : 0 < v) (j : ℤ) :
    (∫ t : ℝ, dualPhase v j t * (normal t:ℂ)) =
      (↑(2*π*√v):ℂ)*(gauss v j:ℂ) := by
  rw [dualPhase_forall,normal_transform,gauss_argument hv,← Complex.ofReal_mul,
    ← gauss_normalization hv,Complex.ofReal_mul]
  where dualPhase_forall : dualPhase v j = fun t => unit (((v-j)/√v)*t) := rfl
lemma coeff_le (S : Finset ℕ) (w : ℕ → ℂ) (F : ℕ → ℕ) (j : ℤ) :
    2*π*‖atom S w F j‖ ≤ ∫ t : ℝ in Set.Ioc (-π) π, ‖cf S w F (unit t)‖ := by
  have he := coefficient_id S w F (by norm_num : (0:ℝ)<1) j
  rw [Real.sqrt_one,mul_one,mul_one,intervalIntegral.integral_of_le
    (neg_le_self Real.pi_pos.le)] at he
  have ht := norm_integral_le_integral_norm (μ:=volume.restrict (Set.Ioc (-π) π))
    (fun t => dualPhase 1 j t * localChar S w F 1 t)
  rw [he] at ht
  simp only [dualPhase,localChar,norm_mul,unit_norm,one_mul,Real.sqrt_one,div_one,
    Complex.norm_real,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 2*π)] at ht
  exact ht
end GLPrime.Law
end
end

-- AngleLaw.Limit
section
noncomputable section
open Finset Filter MeasureTheory OGP.CL
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law
variable {v D : ℝ} {S : Finset ℕ} {w : ℕ → ℂ} {F : ℕ → ℕ}
def area := ∫ t : ℝ, majorant 0 t
def densityCost := area / (2*π) + 1
lemma area_nn : 0 ≤ area := integral_nonneg (majorant_nn le_rfl)
lemma cost_pos : 0 < densityCost := add_pos_of_nonneg_of_pos
  (div_nonneg area_nn (by positivity)) one_pos
lemma majorant_le (hd : 0 ≤ D) (t : ℝ) : majorant D t ≤ (D+1)*majorant 0 t := by
  unfold majorant
  rw [← mul_assoc,zero_add,one_mul,mul_add (D+1)]
  exact mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (le_mul_of_one_le_left (by positivity) (by linarith))) (decay_nn _)
lemma Pulse.pointwise (h : Pulse S w F v D) (hv : 0 < v) (hd : 0 ≤ D) (t : ℝ) :
    ‖extended S w F v t - (normal t:ℂ)‖ ≤
      (D+1)*majorant 0 t/√v + (region v).indicator (fun _ => D/v) t := by
  have hm := div_le_div_of_nonneg_right (majorant_le hd t) (Real.sqrt_nonneg v)
  by_cases ht : t ∈ region v
  · rw [extended,Set.indicator_of_mem ht,Set.indicator_of_mem ht]
    exact (h.inside hv hd ht).trans (add_le_add hm le_rfl)
  rw [extended,Set.indicator_of_notMem ht,Set.indicator_of_notMem ht,zero_sub,norm_neg,
    Complex.norm_real,Real.norm_of_nonneg (normal_pos t).le,add_zero]
  exact (outside hv hd ht).trans hm
lemma dual_integrable {f : ℝ → ℂ} (hf : Integrable f) (v : ℝ) (j : ℤ) :
    Integrable (fun t => dualPhase v j t * f t) := by
  refine hf.norm.mono' ((dual_continuous v j).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun t => ?_)
  rw [norm_mul,dualPhase,unit_norm,one_mul]
lemma Pulse.integrated (h : Pulse S w F v D) (hv : 0 < v) (hd : 0 ≤ D) (j : ℤ) :
    2*π*√v*‖atom S w F j-(gauss v j:ℂ)‖ ≤
      (D+1)*area/√v + 2*π*√v*(D/v) := by
  have he : Integrable (extended S w F v) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (local_continuous S w F v).integrableOn_Ioc
  have hn : Integrable (fun t => (normal t:ℂ)) := normal_integrable.ofReal
  have h₁ := ((majorant_integrable 0).const_mul (D+1)).div_const (√v)
  have h₂ : Integrable ((region v).indicator (fun _ => D/v)) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr continuous_const.integrableOn_Ioc
  have hb : ∀ᵐ t : ℝ,
      ‖dualPhase v j t * extended S w F v t - dualPhase v j t * (normal t:ℂ)‖ ≤
      (D+1)*majorant 0 t/√v + (region v).indicator (fun _ => D/v) t := by
    refine ae_of_all _ fun t => ?_
    rw [← mul_sub,norm_mul,dualPhase,unit_norm,one_mul]
    exact h.pointwise hv hd t
  have ht := norm_integral_le_of_norm_le (h₁.add h₂) hb
  simp only [Pi.add_apply] at ht
  rw [integral_sub (dual_integrable he v j) (dual_integrable hn v j),
    integral_atom S w F hv,integral_gauss hv,← mul_sub,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2*π*√v),integral_add h₁ h₂,integral_div,
    integral_const_mul,region,integral_indicator measurableSet_Ioc,setIntegral_const,
    Real.volume_real_Ioc,smul_eq_mul,max_eq_left (by linarith [show 0 < π*√v by positivity])] at ht
  rw [show π*√v - -(π*√v) = 2*π*√v by ring] at ht
  exact ht
theorem Pulse.local_limit (h : Pulse S w F v D) (hv : 0 < v) (hd : 0 ≤ D) (j : ℤ) :
    ‖atom S w F j-(gauss v j:ℂ)‖ ≤ densityCost*(D+1)/v := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*π*√v)
  refine (h.integrated hv hd j).trans ?_
  calc
    _ ≤ (D+1)*area/√v + 2*π*√v*((D+1)/v) := by
      gcongr
      linarith
    _ = _ := by
      rw [densityCost]
      field_simp
      rw [Real.sq_sqrt hv.le]
      ring
end GLPrime.Law
end
end

-- AngleLaw.Discard
section
noncomputable section
open Finset Filter MeasureTheory OGP.CL
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law
variable {Y B : ℝ} {S V : Finset ℕ} {w : ℕ → ℂ} {F : ℕ → ℕ} {j : ℤ}
def period := Set.Ioc (-π) π
lemma vol_period : volume.real period = 2*π := by
  rw [period,Real.volume_real_Ioc,max_eq_left (by linarith [Real.pi_pos])]
  ring
lemma coeff_uniform (h : ∀ z : ℂ, ‖z‖ = 1 → ‖cf S w F z‖ ≤ B) (j : ℤ) :
    ‖atom S w F j‖ ≤ B := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*π)
  refine (coeff_le S w F j).trans ?_
  have hi : IntegrableOn (fun t => ‖cf S w F (unit t)‖) period :=
    (cf_continuous S w F).norm.integrableOn_Ioc
  have hc : IntegrableOn (fun _ => B) period := continuous_const.integrableOn_Ioc
  refine (integral_mono hi hc (fun t => h _ (unit_norm t))).trans_eq ?_
  rw [setIntegral_const,vol_period,smul_eq_mul]
end GLPrime.Law
end
end

-- AngleLaw.Joint
section
noncomputable section
open Finset Filter OGP.Gain.Pairs
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law
variable {v E y X : ℝ} {S : Finset ℕ} {w : ℕ → ℂ} {F : ℕ → ℕ}
  {n N k h m : ℕ} {j : ℤ} {θ : ℕ → ℝ} {ζ : ℂ → ℂ} {a : ℕ → ℂ}
  {χ : DirichletCharacter ℂ N} {J : Set ℝ}
def test (X : ℝ) (n : ℕ) : ℂ := (log n:ℂ) / X
def degree (S : Finset ℕ) (F : ℕ → ℕ) (j : ℤ) :=
  S.filter fun n => (F n:ℤ) = j
def joint (S : Finset ℕ) (F : ℕ → ℕ) (θ : ℕ → ℝ) (X : ℝ) (J : Set ℝ) (j : ℤ) :=
  (∑ p ∈ S.filter (fun p => θ p ∈ J ∧ (F p:ℤ) = j), log p) / X
def Main (S : Finset ℕ) (F : ℕ → ℕ) (X v E : ℝ) : Prop :=
  ∀ j : ℤ, ‖atom S (test X) F j - (gauss v j:ℂ)‖ ≤ E
def Moments (S : Finset ℕ) (F : ℕ → ℕ) (θ : ℕ → ℝ) (X y : ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → (m:ℝ) ≤ y → ∀ j : ℤ,
    ‖atom S (Circle.coeff θ m) F j‖ ≤ X / y^2
lemma zeroth (S : Finset ℕ) (F : ℕ → ℕ) (X : ℝ) (j : ℤ) :
    atom S (test X) F j = ↑((∑ p ∈ degree S F j, logwt p) / X) := by
  simp only [test,degree,atom,logwt,Complex.ofReal_div,Complex.ofReal_sum,sum_div]
lemma real_part (S : Finset ℕ) (F : ℕ → ℕ) (θ : ℕ → ℝ) (m : ℕ) (j : ℤ) :
    mom (degree S F j) logwt θ m = (atom S (Circle.coeff θ m) F j).re := by
  simp only [mom,degree,logwt,atom,Circle.coeff,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
lemma report (S : Finset ℕ) (F : ℕ → ℕ) (θ : ℕ → ℝ) (X : ℝ) (J : Set ℝ) (j : ℤ) :
    joint S F θ X J j = bin (degree S F j) logwt θ J / X := by
  rw [joint,bin,← sum_filter,degree,filter_filter]
  simp only [and_comm,logwt]
lemma moments_cost (hx : 0 < X) (hy : 2 ≤ y) (hp : Moments S F θ X y)
    (ht : (∑ p ∈ degree S F j, logwt p) ≤ 2*X) :
    cost (degree S F j) logwt θ ⌊y⌋₊ ≤ 5*X/y := by
  have h₀ : 0 < y := by linarith
  have hy' : 2 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using hy)
  have hM := Nat.floor_le h₀.le
  have hh : y ≤ 2*(⌊y⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one y,hy]
  have hh' : (0:ℝ) < ⌊y⌋₊ := by linarith
  have hs : (∑ p ∈ degree S F j, logwt p) / ⌊y⌋₊ ≤ 4*X/y := by
    rw [div_le_div_iff₀ hh' h₀]
    exact (mul_le_mul ht hh h₀.le (by positivity)).trans_eq (by ring)
  have hu : (∑ m ∈ Icc 1 ⌊y⌋₊, |mom (degree S F j) logwt θ m|) ≤ X/y := by
    refine (sum_le_card_nsmul _ _ (X/y^2) ?_).trans ?_
    · intro m hm
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hm
      rw [real_part]
      exact (Complex.abs_re_le_norm _).trans (hp m h₁ ((Nat.cast_le.mpr h₂).trans hM) j)
    rw [Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ X/y^2)).trans_eq (by field_simp)
  exact (add_le_add hs hu).trans_eq (by ring)
lemma log_nn (hp : n ∈ good N X) : 0 ≤ logwt n :=
  Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.1.one_le)
lemma scaled (hx : 0 < X) {A B C D : ℝ} (hc : 0 ≤ C) (hc' : C ≤ 1)
    (h₀ : |B/X - D| ≤ E) {K : ℝ} (ha : |A - C*B| ≤ K*X) :
    |A/X-C*D| ≤ K+E := by
  rw [show A/X-C*D = (A-C*B)/X+C*(B/X-D) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div,abs_of_pos hx,div_le_iff₀ hx]
    exact ha
  rw [abs_mul,abs_of_nonneg hc]
  exact (mul_le_of_le_one_left (abs_nonneg _) hc').trans h₀
theorem joint_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ {N : ℕ} {X y v E : ℝ} {S : Finset ℕ} {F : ℕ → ℕ}
      {θ : ℕ → ℝ}, 0 < X → 2 ≤ y → (∑ p ∈ good N X, logwt p) ≤ 2*X →
      S ⊆ good N X → (∀ p ∈ S, θ p ∈ Set.Icc 0 π) →
      Main S F X v E → Moments S F θ X y →
      ∀ J : Set ℝ, ∀ j : ℤ, J.OrdConnected → J ⊆ Set.Icc 0 π →
       |joint S F θ X J j - ST J * gauss v j| ≤ K/y + E := by
  obtain ⟨C,hC,ht⟩ := transfer
  refine ⟨5*C,by positivity,?_⟩
  intro N X y v E S F θ hx hy h₀ hs ha hm hp J j hJ hj
  have hu : degree S F j ⊆ S := filter_subset _ _
  have hd : (∑ p ∈ degree S F j, logwt p) ≤ 2*X :=
    (sum_le_sum_of_subset_of_nonneg (hu.trans hs) (fun _ h _ => log_nn h)).trans h₀
  have hM : 2 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using hy)
  have he := hm j
  rw [zeroth,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at he
  rw [report]
  apply scaled hx (st_nn _) (st_le hj) he
  exact (ht _ hM _ _ θ (fun _ h => log_nn (hs (hu h))) (fun _ h => ha _ (hu h)) J hJ hj).trans
    ((mul_le_mul_of_nonneg_left (moments_cost hx hy hp hd) hC.le).trans_eq (by ring))
end GLPrime.Law
end
end

end Ogp01AnglesFixedProof
end SignedDelta
