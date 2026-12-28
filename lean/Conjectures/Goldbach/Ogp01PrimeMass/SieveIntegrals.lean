import Mathlib
-- SPDX-License-Identifier: Apache-2.0

/-!
# The real-variable estimates for the mixed half-dimensional sieve

Adapted under Apache-2.0 from the Goldbach project's
Iwaniec1972PrimesSumTwoSquaresPlusOne at 80eb871e1024ac20ca4a76c2c7708bd8177bc7b1.
Each section below credits its original module. The estimates here are isolated
from the progression and representation theorems for the sum of two squares.
We need the real change of variables, contraction and endpoint bound for a
different set of primes. All declarations live in the prime-mass namespace.
-/

namespace Ogp01PrimeMassProof

-- Iwaniec1972PrimesSumTwoSquaresPlusOne.LogKernel
section
open MeasureTheory Real Set
namespace SieveIntegrals

noncomputable def sieveCoordinate (L t : ℝ) := Real.sqrt (L/Real.log t-1)

/-- Exact change of variables from the prime quadrature to a continuous terminal row. -/
theorem log_kernel_substitution {a b L : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hb : Real.log b < L) (g : ℝ → ℝ)
    (hg : ContinuousOn g (sieveCoordinate L '' Set.Icc a b)) :
    Real.sqrt L * (∫ t in a..b, g (sieveCoordinate L t) /
      (2*t*Real.log t*Real.sqrt (L-Real.log t))) =
    ∫ v in sieveCoordinate L b..sieveCoordinate L a, g v / Real.sqrt (1+v^2) := by
  let V := sieveCoordinate L
  let G (v : ℝ) := g v / Real.sqrt (1+v^2)
  let dV (t : ℝ) := -(L/(2*V t*t*(Real.log t)^2))
  have geom (t : ℝ) (ht : t ∈ Set.uIcc a b) :
      0 < t ∧ 0 < Real.log t ∧ Real.log t < L := by
    rw [uIcc_of_le hab] at ht
    have h1 := ha.trans_le ht.1
    exact ⟨zero_lt_one.trans h1,Real.log_pos h1,
      (Real.log_le_log (zero_lt_one.trans h1) ht.2).trans_lt hb⟩
  have derivV (t : ℝ) (ht : t ∈ Set.uIcc a b) : HasDerivAt V (dV t) t := by
    obtain ⟨ht0,hl,hlt⟩ := geom t ht
    have hu : 0 < L/Real.log t-1 := sub_pos.mpr ((one_lt_div hl).mpr hlt)
    have h := ((((hasDerivAt_const t L).div (Real.hasDerivAt_log ht0.ne') hl.ne').sub_const 1).sqrt hu.ne')
    have hh : 0 < V t := Real.sqrt_pos.mpr hu
    convert h using 1
    · rfl
    change -(L/(2*V t*t*(log t)^2)) = (0*log t - L*(t⁻¹))/(log t)^2/(2*V t)
    ring
  have hD : ContinuousOn dV (Set.uIcc a b) := by
    intro t ht
    obtain ⟨ht0,hl,hlt⟩ := geom t ht
    have hV : 0 < V t := Real.sqrt_pos.mpr (sub_pos.mpr ((one_lt_div hl).mpr hlt))
    apply ContinuousAt.continuousWithinAt
    have hden : ContinuousAt (fun x => 2*V x*x*(Real.log x)^2) t :=
      (((continuousAt_const.mul (derivV t ht).continuousAt).mul continuousAt_id).mul ((Real.continuousAt_log ht0.ne').pow 2))
    exact (continuousAt_const.div hden (by change 2*V t*t*(log t)^2 ≠ 0; positivity)).neg
  have hg' : ContinuousOn G (V '' Set.uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hg.div (by fun_prop) (fun v _ => (Real.sqrt_pos.mpr (by positivity)).ne')
  have hs := intervalIntegral.integral_comp_mul_deriv' derivV hD hg'
  have hmul (t : ℝ) (ht : t ∈ Set.uIcc a b) : G (V t)*dV t =
      -(Real.sqrt L*(g (V t)/(2*t*Real.log t*Real.sqrt (L-Real.log t)))) := by
    obtain ⟨ht0,hl,hlt⟩ := geom t ht
    have hL := hl.trans hlt
    have hV0 : 0 < V t := Real.sqrt_pos.mpr (sub_pos.mpr ((one_lt_div hl).mpr hlt))
    have hv2 : (V t)^2 = L/Real.log t-1 :=
      Real.sq_sqrt (sub_nonneg.mpr ((one_le_div hl).mpr hlt.le))
    have hv : V t = Real.sqrt (L-Real.log t)/Real.sqrt (Real.log t) := by
      change Real.sqrt (L/Real.log t-1) = _
      rw [div_sub_one hl.ne',Real.sqrt_div (sub_nonneg.mpr hlt.le)]
    have hr : Real.sqrt (1+(V t)^2) = Real.sqrt L/Real.sqrt (Real.log t) := by
      rw [hv2,show 1+(L/log t-1) = L/log t by ring,Real.sqrt_div hL.le]
    dsimp only [G,dV]; rw [hr]; conv_lhs => enter [2]; rw [hv]
    field_simp [(Real.sqrt_pos.mpr hl).ne',(Real.sqrt_pos.mpr hL).ne',
      (Real.sqrt_pos.mpr (sub_pos.mpr hlt)).ne',ht0.ne',hl.ne']
    ring_nf
    rw [Real.sq_sqrt hl.le,Real.sq_sqrt hL.le]
    ring
  have he := intervalIntegral.integral_congr (a:=a) (b:=b) (μ:=volume) (fun t ht => hmul t ht)
  change (∫ t in a..b, G (V t)*dV t) = _ at hs
  rw [he,intervalIntegral.integral_neg,intervalIntegral.integral_const_mul] at hs
  change _ = ∫ v in V b..V a, G v
  rw [intervalIntegral.integral_symm (a:=V a) (b:=V b) (f:=G)]
  linarith only [hs]

end SieveIntegrals
end

-- Iwaniec1972PrimesSumTwoSquaresPlusOne.Barrier
section
open MeasureTheory Set Real
namespace SieveIntegrals

private noncomputable def R (u : ℝ) := Real.sqrt (1+u^2)
private noncomputable def tailDensity (v : ℝ) := 1/(v^2*R v)
private noncomputable def clippedDensity (v : ℝ) := 1/(max 2 (v^2) * R v)

private theorem rpos (v : ℝ) : 0 < R v := by unfold R; positivity
private theorem rsq (v : ℝ) : (R v)^2 = 1+v^2 := Real.sq_sqrt (by positivity)

private theorem rderiv (v : ℝ) : HasDerivAt R (v/R v) v := by
  have h : HasDerivAt (fun v : ℝ => 1+v^2) (0+2*v^(2-1)*1) v :=
    (hasDerivAt_const v 1).add ((hasDerivAt_id v).pow 2)
  have e : v/R v = (0+2*v^(2-1)*1)/(2*Real.sqrt (1+v^2)) := by
    unfold R; ring
  rw [e]; exact h.sqrt (by positivity)

private theorem tail_integral {u b : ℝ} (hu : 0 < u) (hb : u ≤ b) :
    ∫ v in u..b, tailDensity v ≤ R u/u - 1 := by
  have hder (x : ℝ) (hx : 0 < x) : HasDerivAt (fun v => -(R v/v)) (tailDensity x) x := by
    have H := ((rderiv x).div (hasDerivAt_id x) hx.ne').neg
    have eq : tailDensity x = -((x / R x * x - R x * 1)/x^2) := by
      unfold tailDensity
      field_simp [hx.ne',(rpos x).ne']
      nlinarith only [rsq x]
    rw [eq]; exact H
  have hcont : ContinuousOn tailDensity (Icc u b) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have hx' := hu.trans_le hx.1
    unfold tailDensity R; fun_prop (disch := positivity)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hder x (hu.trans_le ((uIcc_of_le hb ▸ hx).1)))
    (hcont.intervalIntegrable_of_Icc hb)
  have hb1 : 1 ≤ R b/b := (le_div_iff₀ (hu.trans_le hb)).mpr (by
    rw [one_mul]; unfold R; exact Real.le_sqrt_of_sq_le (by linarith))
  linarith only [h,hb1]

private theorem tail_ratio {u : ℝ} (hu : 1 ≤ u) :
    R u/u - 1 ≤ (9/10:ℝ)/(1+u^2) := by
  have hu0 : 0 < u := by linarith
  have hp : 0 < 1+u^2 := by positivity
  have hru := rpos u
  rw [le_div_iff₀ hp]
  have hs : (R u/u - 1) * (1+u^2) = (1+u^2)/(u*(R u+u)) := by
    rw [div_sub_one hu0.ne',div_mul_eq_mul_div,eq_div_iff (by positivity),div_mul_eq_mul_div,div_eq_iff hu0.ne']
    linear_combination (1+u^2)*u*(rsq u)
  rw [hs,div_le_iff₀ (by positivity)]
  have hsq : 1 ≤ u^2 := by nlinarith
  have hratio : (10+u^2)^2 ≤ (9*u*R u)^2 := by
    rw [mul_pow,rsq,mul_pow]
    nlinarith [sq_nonneg (u^2-1),mul_nonneg (sub_nonneg.mpr hsq) (show 0 ≤ u^2+2 by positivity)]
  nlinarith only [(abs_le_of_sq_le_sq' hratio (by positivity)).2]

set_option maxHeartbeats 800000 in
/-- A common contraction factor for the two half-dimensional iteration kernels.
The argument u is the square root of s-1. -/
theorem kernel_contraction {u b : ℝ} (hu : 0 ≤ u) (hb : u ≤ b) :
    (1 ≤ u → (∫ v in u..b, tailDensity v) ≤ (19/20:ℝ)/(1+u^2)) ∧
    (∫ v in u..b, clippedDensity v) ≤ (19/20:ℝ)/(1+u^2) := by
  have htail {x t : ℝ} (hx : 1 ≤ x) (ht : x ≤ t) :=
    (tail_integral (by linarith : 0<x) ht).trans (tail_ratio hx)
  have hweak (x : ℝ) : (9/10:ℝ)/(1+x^2) ≤ (19/20:ℝ)/(1+x^2) := by
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  refine ⟨fun h => (htail h hb).trans (hweak u),?_⟩
  have hclip : Continuous clippedDensity := by
    have hn (v : ℝ) : max 2 (v^2) * Real.sqrt (1+v^2) ≠ 0 :=
      (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_left ..)) (rpos v)).ne'
    unfold clippedDensity R; fun_prop (disch := exact hn _)
  let w := Real.sqrt 2
  have hw : w^2=2 := Real.sq_sqrt (by norm_num)
  have hw1 : 1 ≤ w := by dsimp [w]; norm_num
  have heq {x t : ℝ} (hx : w ≤ x) (ht : x ≤ t) :
      (∫ v in x..t, clippedDensity v) = ∫ v in x..t, tailDensity v := by
    apply intervalIntegral.integral_congr
    intro v hv
    have h := hx.trans ((uIcc_of_le ht ▸ hv).1)
    have hs : 2 ≤ v^2 := by nlinarith only [hw,mul_self_le_mul_self (by linarith : 0 ≤ w) h]
    simp [clippedDensity,tailDensity,max_eq_right hs]
  by_cases h : w ≤ u
  · rw [heq h hb]
    exact (htail (hw1.trans h) hb).trans (hweak u)
  have hwu := le_of_not_ge h
  let t := max w b
  have hbt : b ≤ t := le_max_right _ _
  have hwt : w ≤ t := le_max_left _ _
  have hupp : (∫ v in u..b, clippedDensity v) ≤ ∫ v in u..t, clippedDensity v := by
    apply intervalIntegral.integral_mono_interval le_rfl hb hbt
    · exact Filter.Eventually.of_forall fun x => by
        change 0 ≤ 1/(max 2 (x^2)*R x)
        exact div_nonneg zero_le_one (mul_nonneg ((by norm_num : (0:ℝ)≤2).trans (le_max_left ..)) (rpos x).le)
    · exact hclip.intervalIntegrable _ _
  apply hupp.trans
  rw [← intervalIntegral.integral_add_adjacent_intervals (b:=w) (hclip.intervalIntegrable _ _) (hclip.intervalIntegrable _ _),
    heq le_rfl hwt]
  have hfirst : (∫ v in u..w, clippedDensity v) ≤ (w-u)/2 := by
    have H := intervalIntegral.integral_mono_on hwu (hclip.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _ : IntervalIntegrable (fun _ : ℝ => (1/2:ℝ)) volume u w)
      (fun v _ => by
        have hr : 1 ≤ R v := by unfold R; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg v])
        dsimp [clippedDensity]
        apply one_div_le_one_div_of_le (by norm_num)
        nlinarith only [mul_le_mul (le_max_left (2:ℝ) (v^2)) hr (by norm_num) (by positivity)])
    simpa [intervalIntegral.integral_const,smul_eq_mul,div_eq_mul_inv] using H
  have hlast := tail_integral (by linarith : 0<w) hwt
  have hr : R w/w -1 ≤ (23/100:ℝ) := by
    have h1 : R w ≤ 123/100*w := by
      have hs := rsq w
      exact (abs_le_of_sq_le_sq' (show (R w)^2 ≤ (123/100*w)^2 by nlinarith only [hs,hw]) (by linarith)).2
    rw [sub_le_iff_le_add,div_le_iff₀ (by linarith)]
    linarith only [h1]
  have hw' : w ≤ (142/100:ℝ) := by nlinarith [sq_nonneg (w-142/100)]
  apply le_trans (add_le_add hfirst (hlast.trans hr))
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [mul_nonneg hu (sq_nonneg (u-94/100)),mul_le_mul_of_nonneg_right hw' (by positivity : 0≤1+u^2),hu]

end SieveIntegrals
end

-- Iwaniec1972PrimesSumTwoSquaresPlusOne.ContinuousMass
section
open MeasureTheory Set Finset
open scoped ENNReal
noncomputable section
namespace SieveIntegrals.ContinuousMass

/-- In the coordinate x = sqrt(s), each row integrates columns of constant height. -/
def radius (v : ℝ) := Real.sqrt (1+v^2)
def column (a : ℝ) (h : ℝ → ℝ≥0∞) (x v : ℝ) :=
  if x ∈ Icc a (radius v) then h v / ENNReal.ofReal (radius v) else 0
def step (a : ℝ) (h : ℝ → ℝ≥0∞) (x : ℝ) := ∫⁻ v, column a h x v
def mass (h : ℝ → ℝ≥0∞) := ∫⁻ x, h x

private theorem radius_one (v : ℝ) : 1 ≤ radius v := by
  unfold radius
  rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg v]

private theorem measurable_column (a : ℝ) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    Measurable (Function.uncurry (column a h)) := by
  change Measurable (fun p : ℝ × ℝ => if a ≤ p.1 ∧ p.1 ≤ radius p.2 then
    h p.2 / ENNReal.ofReal (radius p.2) else 0)
  have hr : Measurable (fun p : ℝ × ℝ => radius p.2) := by unfold radius; fun_prop
  exact Measurable.ite ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst hr)) ((hh.comp measurable_snd).div hr.ennreal_ofReal) measurable_const

private theorem measurable_step (a : ℝ) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    Measurable (step a h) := (measurable_column a hh).lintegral_prod_right

/-- The lost interval has length a and its entire height equals the endpoint value. -/
theorem mass_step {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    mass (step a h) + ENNReal.ofReal a * step a h a = mass h := by
  have hr (v : ℝ) := ha'.trans (radius_one v)
  have hp (v : ℝ) : 0 < radius v := zero_lt_one.trans_le (radius_one v)
  have hheight : Measurable (fun v => h v / ENNReal.ofReal (radius v)) := by
    unfold radius; fun_prop
  unfold mass step
  rw [lintegral_lintegral_swap (measurable_column a hh).aemeasurable]
  have hcol (v : ℝ) : (∫⁻ x, column a h x v) =
      h v / ENNReal.ofReal (radius v) * ENNReal.ofReal (radius v-a) := by
    have eq (x : ℝ) : column a h x v = (Icc a (radius v)).indicator (fun _ => h v / ENNReal.ofReal (radius v)) x := by
      by_cases hx : x ∈ Icc a (radius v) <;> simp [column,hx]
    simp_rw [eq]
    rw [lintegral_indicator_const measurableSet_Icc,Real.volume_Icc]
  simp_rw [hcol]
  have haC (v : ℝ) : column a h a v = h v / ENNReal.ofReal (radius v) := by
    simp [column,hr v]
  simp_rw [haC]
  rw [← lintegral_const_mul _ hheight,← lintegral_add_right (fun v : ℝ => h v / ENNReal.ofReal (radius v) * ENNReal.ofReal (radius v-a)) (g:=fun v : ℝ => ENNReal.ofReal a * (h v / ENNReal.ofReal (radius v))) (measurable_const.mul hheight)]
  apply lintegral_congr
  intro v
  rw [mul_comm (ENNReal.ofReal a),←mul_add,←ENNReal.ofReal_add (sub_nonneg.mpr (hr v)) ha,
    sub_add_cancel,ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr (hp v)).ne' ENNReal.ofReal_ne_top]

def first (x : ℝ) : ℝ≥0∞ :=
  (Icc 0 (Real.sqrt 2)).indicator (fun x => ENNReal.ofReal (Real.sqrt 2-x)) x

private theorem first_measurable : Measurable first := by
  apply Measurable.indicator _ measurableSet_Icc
  fun_prop

private theorem first_mass : mass first = 1 := by
  let r := Real.sqrt 2
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hc : Continuous (fun x : ℝ => r-x) := by fun_prop
  change (∫⁻ x, (Icc 0 r).indicator (fun x => ENNReal.ofReal (r-x)) x) = _
  rw [lintegral_indicator measurableSet_Icc,← ofReal_integral_eq_lintegral_ofReal
    (hc.integrableOn_Icc) ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ (fun x hx => sub_nonneg.mpr hx.2)))]
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_sub (f:=fun _ : ℝ => r) (g:=fun x : ℝ => x) (continuous_const.intervalIntegrable 0 r) (continuous_id.intervalIntegrable 0 r),
    intervalIntegral.integral_const,integral_id]
  simp only [sub_zero,smul_eq_mul,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true]
  rw [show r*r - r^2/2 = 1 by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]]
  simp

/-- Each pair starts with the lower row (s at least one), then takes an upper row. -/
def oddRow : ℕ → ℝ → ℝ≥0∞
  | 0 => first
  | n+1 => step 0 (step 1 (oddRow n))

def evenEndpoint (n : ℕ) := step 1 (oddRow n) 1

private theorem rows_measurable (n : ℕ) : Measurable (oddRow n) := by
  induction n with
  | zero => exact first_measurable
  | succ n ih => exact measurable_step _ (measurable_step _ ih)

/-- Every finite sum of continuous lower terminal coefficients is at most one. -/
theorem endpoint_budget (n : ℕ) :
    mass (oddRow n) + ∑ j ∈ range n, evenEndpoint j = 1 := by
  induction n with
  | zero => simpa [oddRow] using first_mass
  | succ n ih =>
    have hU := mass_step (a:=0) (by norm_num) (by norm_num) (measurable_step 1 (rows_measurable n))
    have hL := mass_step (a:=1) (by norm_num) (by norm_num) (rows_measurable n)
    simp only [ENNReal.ofReal_zero,zero_mul,add_zero] at hU
    simp only [ENNReal.ofReal_one,one_mul] at hL
    rw [oddRow,hU,sum_range_succ,add_comm (∑ j ∈ range n, evenEndpoint j),←add_assoc]
    change mass (step 1 (oddRow n)) + step 1 (oddRow n) 1 + _ = _
    rw [hL,ih]

end SieveIntegrals.ContinuousMass
end
end

-- Iwaniec1972PrimesSumTwoSquaresPlusOne.RealRows
section
open Finset Filter MeasureTheory Set Real
open scoped ENNReal
noncomputable section
namespace SieveIntegrals.ContinuousMass

/-- A continuous row extended below its active interval and zero above its support. -/
structure Row where
  f : ℝ → ℝ
  R : ℝ
  R_one : 1 ≤ R
  cont : Continuous f
  nonneg : ∀ x, 0 ≤ f x
  anti : Antitone f
  vanish : ∀ x, R ≤ x → f x = 0

def Row.density (h : Row) (v : ℝ) := h.f v / radius v

theorem Row.cont_density (h : Row) : Continuous h.density :=
  h.cont.div (by unfold radius; fun_prop) (fun v => (sqrt_pos.mpr (by positivity)).ne')

theorem Row.nonneg_density (h : Row) (v : ℝ) : 0 ≤ h.density v :=
  div_nonneg (h.nonneg _) (sqrt_nonneg _)

def rowStart (a x : ℝ) := max a (sqrt ((max 0 x)^2-1))

private theorem start_mono (a : ℝ) : Monotone (rowStart a) := by
  intro x y hxy
  apply max_le_max_left
  apply sqrt_le_sqrt
  exact sub_le_sub_right (pow_le_pow_left₀ (le_max_left ..) (max_le_max_left _ hxy) _) _

def Row.next (h : Row) (a : ℝ) : Row where
  f x := ∫ v in min h.R (rowStart a x)..h.R, h.density v
  R := sqrt (1+h.R^2)
  R_one := le_sqrt_of_sq_le (by nlinarith [sq_nonneg h.R])
  cont := by
    have hc : Continuous (fun t : ℝ => ∫ v in h.R..t, h.density v) :=
      intervalIntegral.continuous_primitive (fun s t => h.cont_density.intervalIntegrable s t) h.R
    have hF : Continuous (fun x => min h.R (rowStart a x)) := by unfold rowStart; fun_prop
    exact (hc.comp hF).neg.congr (fun x => by simp only [Function.comp_apply,Pi.neg_apply]; exact (intervalIntegral.integral_symm _ _).symm)
  nonneg x := intervalIntegral.integral_nonneg (min_le_left ..) (fun v _ => h.nonneg_density v)
  anti := by
    intro x y hxy
    apply intervalIntegral.integral_mono_interval (min_le_min_left _ (start_mono a hxy))
      (min_le_left ..) le_rfl (Eventually.of_forall h.nonneg_density)
      (h.cont_density.intervalIntegrable _ _)
  vanish x hx := by
    have hx0 := (sqrt_nonneg _).trans hx
    have hr : h.R ≤ sqrt ((max 0 x)^2-1) := by
      rw [max_eq_right hx0]
      apply le_sqrt_of_sq_le
      nlinarith only [sq_sqrt (by positivity : (0:ℝ)≤1+h.R^2),
        pow_le_pow_left₀ (sqrt_nonneg _) hx 2]
    unfold rowStart
    rw [min_eq_left (hr.trans (le_max_right a _)),intervalIntegral.integral_same]

def triangle : Row where
  f x := max 0 (sqrt 2-max 0 x)
  R := sqrt 2
  R_one := le_sqrt_of_sq_le (by norm_num)
  cont := by fun_prop
  nonneg x := le_max_left .. 
  anti := by intro x y h; exact max_le_max_left _ (sub_le_sub_left (max_le_max_left _ h) _)
  vanish x hx := max_eq_left (sub_nonpos.mpr (hx.trans (le_max_right ..)))

def embedRow (a : ℝ) (h : Row) (x : ℝ) : ℝ≥0∞ :=
  if a ≤ x then ENNReal.ofReal (h.f x) else 0

theorem first_eq_triangle : first = embedRow 0 triangle := by
  funext x
  by_cases hx : 0 ≤ x
  · by_cases hr : x ≤ sqrt 2
    · simp [first,embedRow,triangle,hx,hr]
    · simp [first,embedRow,triangle,hx,hr,max_eq_left (sub_nonpos.mpr (le_of_not_ge hr))]
  · simp [first,embedRow,hx]

theorem step_eq_real {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : Row) :
    step b (embedRow a h) = embedRow b (h.next a) := by
  funext x
  by_cases hx : b ≤ x
  · let l := min h.R (rowStart a x)
    have hl : l ≤ h.R := min_le_left ..
    have hx0 := hb.trans hx
    have hcol (v : ℝ) : column b (embedRow a h) x v =
        (Icc l h.R).indicator (fun u => ENNReal.ofReal (h.density u)) v := by
      by_cases hvR : h.R ≤ v
      · have hh := h.vanish v hvR
        simp [column,embedRow,Row.density,hh,Set.indicator,ite_self]
      · have hvr := le_of_not_ge hvR
        have cond : v ∈ Icc l h.R ↔ a ≤ v ∧ x ≤ radius v := by
          have hv : v < h.R := lt_of_not_ge hvR
          simp only [Set.mem_Icc,l,min_le_iff,not_le.mpr hv,false_or,hvr,and_true,rowStart,max_eq_right hx0,max_le_iff]
          by_cases hav : a ≤ v
          · have hv0 := ha.trans hav
            simp only [hav,true_and,radius,Real.sqrt_le_iff,Real.le_sqrt hx0 (by positivity : (0:ℝ)≤1+v^2),hv0]
            constructor <;> intro H <;> nlinarith
          · simp [hav]
        have hid : ENNReal.ofReal (h.density v) =
            ENNReal.ofReal (h.f v) / ENNReal.ofReal (radius v) :=
          ENNReal.ofReal_div_of_pos (sqrt_pos.mpr (by positivity))
        by_cases hav : a ≤ v <;> by_cases hxr : x ≤ radius v <;>
          simp [column,embedRow,Set.indicator,cond,hx,hav,hxr,hid]
    change (∫⁻ v, column b (embedRow a h) x v) = _
    simp_rw [hcol]
    rw [lintegral_indicator measurableSet_Icc,←ofReal_integral_eq_lintegral_ofReal
      h.cont_density.integrableOn_Icc (Eventually.of_forall (fun v => h.nonneg_density v)),
      integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hl]
    simp [embedRow,hx,Row.next,l]
  · simp [step,column,embedRow,hx]

theorem kernel_le_next (h : Row) {a x u v : ℝ} (hu : rowStart a x ≤ u) (hv : u ≤ v) :
    (∫ t in u..v, h.density t) ≤ (h.next a).f x := by
  let l := min h.R (rowStart a x)
  let r := max h.R v
  have hl : l ≤ u := (min_le_right ..).trans hu
  have hvr : v ≤ r := le_max_right ..
  have hr : h.R ≤ r := le_max_left ..
  have he : ∫ t in h.R..r, h.density t = 0 := by
    calc
      _ = ∫ _t in h.R..r, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hr] at ht
        simp [Row.density,h.vanish _ ht.1]
      _ = _ := intervalIntegral.integral_zero
  have H := intervalIntegral.integral_mono_interval hl hv hvr
    (Eventually.of_forall h.nonneg_density) (h.cont_density.intervalIntegrable (μ:=volume) l r)
  have HH := intervalIntegral.integral_add_adjacent_intervals (h.cont_density.intervalIntegrable (μ:=volume) l h.R)
    (h.cont_density.intervalIntegrable h.R r)
  rw [he,add_zero] at HH
  exact H.trans_eq HH.symm

end SieveIntegrals.ContinuousMass
end
end

end Ogp01PrimeMassProof
