import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z12Lobe
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z09Outside

section PartLawSign
noncomputable section
namespace Twist
open Osc MeasureTheory Set Real

def lawSign (v t : ℝ) := cos (2*v*√t)*cut (v*√(-t))^2
def signAt (t : ℝ) := ∫ v in Icc (1:ℝ) 2, bump v * lawSign v t
lemma lawSign_ct : Continuous (Function.uncurry lawSign) := by
  unfold Function.uncurry lawSign
  have h := cut_ct
  fun_prop
lemma lawSign_arg (v : ℝ) : Continuous (lawSign v) := by
  have h := cut_ct
  unfold lawSign;fun_prop
lemma lawSign_var (t : ℝ) : Continuous (fun v => lawSign v t) := by
  have h := cut_ct
  unfold lawSign;fun_prop
lemma lawSign_pos {t : ℝ} (ht : 0 ≤ t) (v : ℝ) : lawSign v t = cos (2*v*√t) := by
  rw [lawSign,sqrt_eq_zero_of_nonpos (neg_nonpos.mpr ht),mul_zero]
  norm_num [cut]
lemma lawSign_neg {t : ℝ} (ht : t ≤ 0) (v : ℝ) : lawSign v t = cut (v*√(-t))^2 := by
  rw [lawSign,sqrt_eq_zero_of_nonpos ht,mul_zero,cos_zero,one_mul]
lemma lawSign_le (v t : ℝ) : |lawSign v t| ≤ 1 := by
  rw [lawSign,abs_mul,abs_of_nonneg (sq_nonneg (cut _))]
  exact mul_le_one₀ (abs_cos_le_one _) (sq_nonneg _) (pow_le_one₀ (cut_nn _) (cut_le _))

lemma cos_quad (a b : ℝ) : |cos a-cos b| ≤ |a^2-b^2|/2 := by
  rw [cos_sub_cos,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (abs_sin_le_abs) zero_le_two) (abs_sin_le_abs)
    (abs_nonneg _) (by positivity)).trans_eq
  rw [sq_sub_sq,abs_mul,abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring
end Twist
end
end PartLawSign

section PartLawLip
noncomputable section
namespace Twist
open Osc MeasureTheory Set Real
variable {L R q t u v : ℝ} {b : Base}

lemma cut_quad {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    |cut a^2-cut d^2| ≤ 24*|a^2-d^2| := by
  by_cases h : a+d ≤ 1
  · have hx : cut a = 1 := ite_eq_left (by rw [abs_of_nonneg ha];linarith)
    have hy : cut d = 1 := ite_eq_left (by rw [abs_of_nonneg hd];linarith)
    rw [hx,hy,sub_self,abs_zero]
    positivity
  rw [sq_sub_sq,sq_sub_sq,abs_mul,abs_mul,
    abs_of_nonneg (add_nonneg (cut_nn _) (cut_nn _)),abs_of_nonneg (add_nonneg ha hd)]
  have hl := cut_lip a d
  have hh := mul_le_mul (show cut a+cut d ≤ 2 by linarith [cut_le a,cut_le d])
    hl (abs_nonneg _) zero_le_two
  have he := le_mul_of_one_le_left (abs_nonneg (a-d)) (le_of_not_ge h)
  nlinarith

lemma rootsquare (t u : ℝ) : |(√t)^2-(√u)^2| ≤ |t-u| := by
  rw [sq_sqrt',sq_sqrt']
  rcases le_total 0 t with ht|ht <;> rcases le_total 0 u with hu|hu <;>
    simp only [max_eq_left ht,max_eq_right ht,max_eq_left hu,max_eq_right hu]
  · exact le_rfl
  · rw [sub_zero,abs_of_nonneg ht];linarith [le_abs_self (t-u)]
  · rw [zero_sub,abs_neg,abs_of_nonneg hu];linarith [neg_le_abs (t-u)]
  simp

lemma lawSign_lip (hv : v ∈ Icc (1:ℝ) 2) (t u : ℝ) :
    |lawSign v t-lawSign v u| ≤ 104*|t-u| := by
  have hp := zero_le_one.trans hv.1
  have hq : v^2 ≤ 4 := by nlinarith [hv.2]
  have hi : |cos (2*v*√t)-cos (2*v*√u)| ≤ 8*|t-u| := by
    refine (cos_quad ..).trans ?_
    rw [mul_pow (2*v),mul_pow (2*v),← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
    have he := mul_le_mul (show (2*v)^2 ≤ 16 by nlinarith) (rootsquare t u)
      (abs_nonneg _) (by norm_num)
    linarith
  have hj : |cut (v*√(-t))^2-cut (v*√(-u))^2| ≤ 96*|t-u| := by
    refine (cut_quad (by positivity) (by positivity)).trans ?_
    rw [mul_pow v,mul_pow v,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
    have he := mul_le_mul hq (rootsquare (-t) (-u)) (abs_nonneg _) (by norm_num)
    rw [neg_sub_neg,abs_sub_comm u t] at he
    linarith
  unfold lawSign
  let a := cos (2*v*√t)
  let d := cos (2*v*√u)
  let c := cut (v*√(-t))^2
  let e := cut (v*√(-u))^2
  change |a*c-d*e| ≤ _
  rw [show a*c-d*e = (a-d)*c+d*(c-e) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  have hc : |c| ≤ 1 := by unfold c;rw [abs_of_nonneg (sq_nonneg _)];exact pow_le_one₀ (cut_nn _) (cut_le _)
  exact (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hc).trans hi)
    ((mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans hj)).trans_eq (by ring)
end Twist
end
end PartLawLip

section PartSignData
noncomputable section
namespace Twist
open Osc MeasureTheory Set Real
variable {L R q t u v : ℝ} {b : Base}

lemma law_int (t : ℝ) : IntegrableOn (fun v => bump v * lawSign v t) (Icc 1 2) :=
  (bump.continuous.mul (lawSign_var _)).integrableOn_Icc
lemma unit_real {D : ℝ} {F : ℝ → ℝ} (hb : ∀ v ∈ Icc (1:ℝ) 2, |F v| ≤ D) :
    |∫ v in Icc (1:ℝ) 2, F v| ≤ D := by
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top hb).trans_eq ?_
  norm_num [Measure.real,volume_Icc]
lemma signAt_le (t : ℝ) : |signAt t| ≤ 1 := by
  refine unit_real fun v _ => ?_
  rw [abs_mul,abs_of_nonneg bump.nonneg]
  exact mul_le_one₀ bump.le_one (abs_nonneg _) (lawSign_le ..)

lemma signAt_lip (t u : ℝ) : |signAt t-signAt u| ≤ 104*|t-u| := by
  rw [signAt,signAt,← integral_sub (law_int _) (law_int _)]
  refine unit_real fun v hv => ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg bump.nonneg]
  exact (mul_le_of_le_one_left (abs_nonneg _) bump.le_one).trans (lawSign_lip hv t u)

lemma signAt_ct : Continuous signAt :=
  (LipschitzWith.of_dist_le_mul (K := (104 : NNReal)) (fun x y => by
    simpa [Real.dist_eq] using signAt_lip x y)).continuous

def totalSign (R : ℝ) := ∫ t in Icc (-(R^2)) (R^2), signAt t
end Twist
end
end PartSignData

section PartNegIntegral
noncomputable section
namespace Twist
open Osc MeasureTheory Set Real
variable {L R q t u v : ℝ} {b : Base}

def below (R v : ℝ) := ∫ t in Icc (-(R^2)) 0, lawSign v t

lemma below_lower (h : 2 ≤ R) (hv : v ∈ Icc (1:ℝ) 2) :
    1/v^2 ≤ below R v := by
  have hp := zero_lt_one.trans_le hv.1
  have hu : 1/v^2 ≤ R^2 :=
    (div_le_self zero_le_one (one_le_pow₀ hv.1)).trans (one_le_pow₀ (by linarith))
  have hs : Icc (-(1/v^2)) 0 ⊆ Icc (-(R^2)) 0 :=
    Icc_subset_Icc (neg_le_neg hu) le_rfl
  have hm := setIntegral_mono_set
    ((lawSign_arg v).integrableOn_Icc (μ := volume) (a := -(R^2)) (b := 0))
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => by
      change 0 ≤ lawSign v t
      rw [lawSign_neg ht.2]
      exact sq_nonneg _) (Filter.Eventually.of_forall hs)
  have he (t : ℝ) (ht : t ∈ Icc (-(1/v^2)) 0) : lawSign v t = 1 := by
    have hx : v*√(-t) ≤ 1 := by
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [mul_pow,sq_sqrt (neg_nonneg.mpr ht.2),one_pow,mul_comm]
      exact (le_div_iff₀ (by positivity : 0 < v^2)).mp (neg_le.mp ht.1)
    rw [lawSign_neg ht.2,cut,ite_eq_left (by rwa [abs_of_nonneg (by positivity)]),one_pow]
  refine le_trans ?_ hm
  rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ => (1:ℝ)) he,setIntegral_const,
    Real.volume_real_Icc]
  simp
end Twist
end
end PartNegIntegral

section PartBelowPrice
noncomputable section
namespace Twist
open Osc MeasureTheory Set Real
variable {L R q t u v : ℝ} {b : Base}

lemma below_upper (h : 2 ≤ R) (hv : v ∈ Icc (1:ℝ) 2) :
    below R v ≤ 4 := by
  have hh (a b : ℝ) := (lawSign_arg v).intervalIntegrable (μ := volume) a b
  rw [below,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
    (neg_nonpos.mpr (sq_nonneg _)),← intervalIntegral.integral_add_adjacent_intervals
      (hh _ (-4)) (hh _ _)]
  have he : (∫ t in -(R^2)..(-4:ℝ), lawSign v t) = 0 := by
    rw [← intervalIntegral.integral_zero (a := -(R^2)) (b := -4)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by nlinarith : -(R^2) ≤ -4)] at ht
    have hp : 2 ≤ √(-t) := le_sqrt_of_sq_le (by linarith [ht.2])
    have hu : 2 ≤ |v*√(-t)| :=
      hp.trans ((le_mul_of_one_le_left (sqrt_nonneg _) hv.1).trans (le_abs_self _))
    rw [lawSign_neg (by linarith [ht.2] : t ≤ 0),cut_off hu];norm_num
  rw [he,zero_add]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
    (fun t _ => lawSign_le v t)).trans ?_
  norm_num

lemma below_split (R v : ℝ) :
    (∫ t in Icc (-(R^2)) (R^2), lawSign v t) =
      below R v + (∫ t in (0:ℝ)..R^2, lawSign v t) := by
  have hh (a b : ℝ) := (lawSign_arg v).intervalIntegrable (μ := volume) a b
  rw [below,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_nonpos.mpr (sq_nonneg _)),
    ← intervalIntegral.integral_of_le (by linarith [sq_nonneg R] : -(R^2) ≤ R^2),
    intervalIntegral.integral_add_adjacent_intervals (hh _ _) (hh _ _)]
end Twist
end
end PartBelowPrice

section PartPosIntegral
noncomputable section
namespace Twist
open Osc MeasureTheory Set Real
variable {L R q t u v : ℝ} {b : Base}

def edgeValue (v r : ℝ) := r/v*sin (2*v*r)+cos (2*v*r)/(2*v^2)
lemma edgeValue_der (hv : 0 < v) (r : ℝ) :
    HasDerivAt (edgeValue v) (cos (2*v*r)*(2*r)) r := by
  have h := (hasDerivAt_id' r).const_mul (2*v)
  convert (((hasDerivAt_id' r).div_const v).mul h.sin).add (h.cos.div_const (2*v^2)) using 1
  · rfl
  simp only [mul_one]
  field_simp
  ring

lemma integral_plus (h : 0 ≤ R) (hv : 0 < v) :
    (∫ t in (0:ℝ)..R^2, lawSign v t) = edgeValue v R-1/(2*v^2) := by
  have hh (r : ℝ) : HasDerivAt (fun r => r^2) (2*r) r := by
    simpa using! (hasDerivAt_id' r).pow 2
  have he := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := R)
    (fun r _ => hh r) (by fun_prop) (lawSign_arg v)
  rw [zero_pow (by decide : 2 ≠ 0)] at he
  rw [← he,show (1:ℝ)/(2*v^2) = edgeValue v 0 by simp [edgeValue],
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := R)
      (fun r _ => edgeValue_der hv r) ((by fun_prop : Continuous
        (fun r => cos (2*v*r)*(2*r))).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le h] at hr
  dsimp only [Function.comp_apply]
  rw [lawSign_pos (sq_nonneg r),sqrt_sq hr.1]
end Twist
end
end PartPosIntegral

section PartWhole
noncomputable section
namespace Twist
open Osc MeasureTheory Set Real
variable {L R q t u v : ℝ} {b : Base}

def whole (R v : ℝ) := ∫ t in Icc (-(R^2)) (R^2), lawSign v t

lemma whole_cost (R : ℝ) :
    IntegrableOn (fun v => bump v*whole R v) (Icc 1 2) ∧
    totalSign R = ∫ v in Icc (1:ℝ) 2, bump v*whole R v := by
  have hi : Integrable (Function.uncurry fun v t => bump v*lawSign v t)
      ((volume.restrict (Icc (1:ℝ) 2)).prod (volume.restrict (Icc (-(R^2)) (R^2)))) := by
    rw [Measure.prod_restrict]
    exact ((bump.continuous.comp continuous_fst).mul lawSign_ct).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have ht := hi.integral_prod_left
  have hh := integral_integral_swap hi
  simp only [Function.uncurry_apply_pair,integral_const_mul] at ht hh
  exact ⟨ht,hh.symm⟩

lemma whole_eq (h : 2 ≤ R) (hv : v ∈ Icc (1:ℝ) 2) :
    whole R v-edgeValue v R = below R v-1/(2*v^2) := by
  rw [whole,below_split,integral_plus (by linarith : 0 ≤ R) (zero_lt_one.trans_le hv.1)]
  ring

lemma whole_box (h : 2 ≤ R) (hv : v ∈ Icc (1:ℝ) 2) :
    1/8 ≤ whole R v-edgeValue v R ∧ whole R v-edgeValue v R ≤ 4 := by
  rw [whole_eq h hv]
  have hp := zero_lt_one.trans_le hv.1
  have he : 1/4 ≤ 1/v^2 := one_div_le_one_div_of_le (by positivity) (by nlinarith [hv.2])
  rw [show 1/(2*v^2) = (1/v^2)/2 by ring]
  constructor <;> linarith [below_lower h hv,below_upper h hv]
end Twist
end
end PartWhole

section PartShaded
noncomputable section
namespace Twist
open Osc MeasureTheory Set Real
variable {L R q t u v : ℝ} {b : Base}

open scoped ContDiff Topology
def shaded (n : ℕ) (v : ℝ) := feel v / (v:ℂ)^n
lemma shaded_smooth (n : ℕ) : ContDiff ℝ ∞ (shaded n) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : x = 0
  · subst x
    have he : shaded n =ᶠ[𝓝 0] fun _ => (0:ℂ) := by
      filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ)<5/4)] with v hv
      have hh : feel v = 0 := by_contra fun hn => (not_lt_of_ge (feel_on hn).1) hv
      rw [shaded,hh,zero_div]
    exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq he
  unfold shaded
  simp only [div_eq_mul_inv]
  exact feel_smooth.contDiffAt.mul
    ((Complex.ofRealCLM.contDiff.contDiffAt.pow n).inv (pow_ne_zero n (Complex.ofReal_ne_zero.mpr h)))

lemma shaded_inside (n : ℕ) : Inside (shaded n) := by
  refine (closure_mono (show Function.support (shaded n) ⊆ Function.support feel from ?_)).trans feel_sup
  exact fun x hx he => hx (by rw [shaded,he,zero_div])
def echo (n : ℕ) (w : ℝ) := transform (shaded n) 1 w
lemma echo_drop (n : ℕ) :
    ∃ C : ℝ, ∀ w, ‖echo n w‖ * |w|^2 ≤ C := rapid 2 (shaded_smooth n) (shaded_inside n)

lemma echo_int (n : ℕ) (w : ℝ) :
    echo n w = ∫ v in Icc (1:ℝ) 2, shaded n v * cis (w*v) := by
  rw [echo,transform,integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num)]
end Twist
end
end PartShaded

section PartEcho
noncomputable section
namespace Twist
open Osc MeasureTheory Set Real
variable {L R q t u v : ℝ} {b : Base}

def termE (n : ℕ) (R v : ℝ) := shaded n v * cis (2*R*v)
lemma termE_int (n : ℕ) (R : ℝ) : IntegrableOn (termE n R) (Icc 1 2) :=
  ((shaded_smooth n).continuous.mul (cis_cont.comp
    (continuous_const.mul continuous_id'))).integrableOn_Icc

lemma termE_eq (v R : ℝ) :
    bump v * edgeValue v R = R*(termE 1 R v).im + (termE 2 R v).re/2 := by
  have he : cis (2*R*v) = (cos (2*v*R):ℂ) + (sin (2*v*R):ℂ)*Complex.I := by
    rw [cis,mul_right_comm,Complex.exp_mul_I,Complex.ofReal_sin,Complex.ofReal_cos]
  simp only [termE,he,shaded,feel,pow_one,← Complex.ofReal_pow,← Complex.ofReal_div,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.I_re,
    Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,edgeValue]
  ring

def edgeAvg (R : ℝ) := ∫ v in Icc (1:ℝ) 2, bump v * edgeValue v R
lemma edgeAvg_int (R : ℝ) :
    IntegrableOn (fun v => bump v*edgeValue v R) (Icc (1:ℝ) 2) := by
  simp_rw [termE_eq]
  exact ((termE_int 1 R).im.const_mul R).add ((termE_int 2 R).re.div_const 2)

lemma edgeAvg_echo (R : ℝ) :
    edgeAvg R = R*(echo 1 (2*R)).im + (echo 2 (2*R)).re/2 := by
  unfold edgeAvg
  simp_rw [termE_eq]
  have hi : IntegrableOn (fun v => R*(termE 1 R v).im) (Icc 1 2) := (termE_int 1 R).im.const_mul R
  have hj : IntegrableOn (fun v => (termE 2 R v).re/2) (Icc 1 2) := (termE_int 2 R).re.div_const 2
  rw [integral_add hi hj,
    integral_const_mul,integral_div,echo_int,echo_int]
  exact congrArg₂ (fun x y : ℝ => R*x + y/2) (integral_im (termE_int 1 R))
    (integral_re (termE_int 2 R))
end Twist
end
end PartEcho
