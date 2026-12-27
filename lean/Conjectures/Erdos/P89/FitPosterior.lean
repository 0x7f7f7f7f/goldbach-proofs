import Mathlib
import Conjectures.Erdos.P89.AngularLimit

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- FitPosterior -/
section
noncomputable section
open MeasureTheory Filter Set Real
open scoped Classical ENNReal Topology

namespace Erdos89.Law

variable {Ω X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def slack (x : ℝ) := x - 1 - log x
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def shortage (x : ℝ) := max (1-x) 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem slack_nn {x : ℝ} (hx : 0 < x) : 0 ≤ slack x :=
  sub_nonneg.mpr (log_le_sub_one_of_pos hx)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem slack_sqrt {x : ℝ} (hx : 0 < x) : (√x-1)^2 ≤ slack x := by
  have h := log_le_sub_one_of_pos (sqrt_pos.mpr hx)
  rw [log_sqrt hx.le] at h
  unfold slack
  linarith only [h,sq_sqrt hx.le]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem shortage_sq {x : ℝ} (hx : 0 < x) : shortage x ^ 2 ≤ 4 * slack x := by
  have h := slack_sqrt hx
  unfold shortage
  rcases le_total 1 x with hl|hl
  · rw [max_eq_right (by linarith)]
    linarith [slack_nn hx]
  rw [max_eq_left (by linarith)]
  have hh : 1 - x ≤ 2*(1 - √x) := by
    linarith only [sq_sqrt hx.le,sq_nonneg (√x-1)]
  linarith only [pow_le_pow_left₀ (sub_nonneg.mpr hl) hh 2,h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem shortage_nn (x : ℝ) : 0 ≤ shortage x := le_max_right _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem add_shortage (x : ℝ) : 1 ≤ x + shortage x := by
  linarith [show 1-x ≤ shortage x from le_max_left _ _]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem slack_tendsto {x : ℕ → ℝ} (hx : ∀ i, 0 < x i)
    (h : Tendsto (fun i => slack (x i)) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 1) := by
  have hs : Tendsto (fun i => √(x i)) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h.eventually_lt_const (sq_pos_of_pos hε)] with i hi
    rw [Real.dist_eq]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (by rw [sq_abs]; exact (slack_sqrt (hx i)).trans_lt hi)
  simpa only [sq_sqrt (hx _).le,one_pow] using hs.pow 2

variable (p : Law Ω)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def draw (f : Ω → X) : Measure X := p.mix (fun x => Measure.dirac (f x))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
instance draw_prob (f : Ω → X) : IsProbabilityMeasure (p.draw f) :=
  p.mix_prob (fun _ _ => inferInstance)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem draw_integral (f : Ω → X) [MeasurableSingletonClass X] (g : X → ℝ) :
    ∫ x, g x ∂p.draw f = p.avg (fun x => g (f x)) := by
  rw [draw,mix_integral _ (fun x => Measure.dirac (f x)) g (fun _ _ => integrable_dirac (by simp))]
  simp only [integral_dirac]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem draw_lintegral (f : Ω → X) [MeasurableSingletonClass X] (g : X → ℝ≥0∞) :
    ∫⁻ x, g x ∂p.draw f = ∑ x ∈ p.space, ENNReal.ofReal (p.wt x) * g (f x) := by
  rw [draw,mix_lintegral]
  simp only [lintegral_dirac]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem avg_square (f : Ω → ℝ) : p.avg f ^ 2 ≤ p.avg (fun x => f x ^ 2) := by
  have hh := p.avg_nonneg (f:=fun x => f x ^ 2 - (2*p.avg f)*f x + p.avg f ^ 2)
    (fun x _ => by linarith [sq_nonneg (f x - p.avg f)])
  rw [avg_add,avg_sub,avg_mul,avg_const] at hh
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem avg_shortage {w : Ω → ℝ} (hw : ∀ x ∈ p.space, 0 < w x) :
    p.avg (fun x => shortage (w x)) ≤ 2 * √(p.avg (fun x => slack (w x))) := by
  have he := p.avg_mono (f:=fun x => shortage (w x) ^ 2) (g:=fun x => 4 * slack (w x))
    (fun x hx => shortage_sq (hw x hx))
  rw [p.avg_mul] at he
  have hn := p.avg_nonneg (f:=fun x => slack (w x)) (fun x hx => slack_nn (hw x hx))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hn]
  linarith [p.avg_square (fun x => shortage (w x))]

end Erdos89.Law

end

noncomputable section
open MeasureTheory Filter Set Real
open scoped Classical ENNReal Topology

namespace Erdos89.Law

variable {Ω X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

variable (p : Law Ω)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem mix_deficit {m : Ω → Measure X}
    (hm : ∀ x ∈ p.space, IsProbabilityMeasure (m x)) {w : Ω → ℝ}
    (hw : ∀ x ∈ p.space, 0 ≤ w x) (s : Set X) :
    p.mix m s ≤ (∑ x ∈ p.space, ENNReal.ofReal (p.wt x * w x) * m x s) +
      ENNReal.ofReal (p.avg (fun x => shortage (w x))) := by
  rw [mix_eval,avg,ENNReal.ofReal_sum_of_nonneg (fun x hx =>
    mul_nonneg (p.pos _ hx).le (shortage_nn _)),← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  have := hm x hx
  have hp := (p.pos x hx).le
  have hh := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_shortage (w x)) hp)
  rw [mul_one,mul_add,ENNReal.ofReal_add (mul_nonneg hp (hw x hx))
    (mul_nonneg hp (shortage_nn _))] at hh
  refine (mul_le_mul_left hh (m x s)).trans ?_
  rw [add_mul]
  exact add_le_add_right (mul_le_of_le_one_right bot_le (prob_le_one)) _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem mix_slack {m : Ω → Measure X}
    (hm : ∀ x ∈ p.space, IsProbabilityMeasure (m x)) {w : Ω → ℝ}
    (hw : ∀ x ∈ p.space, 0 < w x) (s : Set X) :
    p.mix m s ≤ (∑ x ∈ p.space, ENNReal.ofReal (p.wt x * w x) * m x s) +
      ENNReal.ofReal (2 * √(p.avg (fun x => slack (w x)))) :=
  (p.mix_deficit hm (fun _ hx => (hw _ hx).le) s).trans
    (add_le_add_right (ENNReal.ofReal_le_ofReal (p.avg_shortage hw)) _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem avg_pos {w : Ω → ℝ} (hw : ∀ x ∈ p.space, 0 < w x) : 0 < p.avg w :=
  Finset.sum_pos (fun x hx => mul_pos (p.pos x hx) (hw x hx)) p.nonempty

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem avg_slack {w : Ω → ℝ} (hw : ∀ x ∈ p.space, 0 < w x) :
    p.avg (fun x => slack (w x / p.avg w)) =
      log (p.avg w) - p.avg (fun x => log (w x)) := by
  have hp := p.avg_pos hw
  have he : p.avg (fun x => log (w x / p.avg w)) = p.avg (fun x => log (w x)-log (p.avg w)) :=
    p.avg_congr fun x hx => log_div (hw x hx).ne' hp.ne'
  unfold slack
  rw [avg_sub,he,avg_sub,avg_sub,avg_div,avg_const,avg_const,div_self hp.ne']
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def tilt (w : Ω → ℝ) (hw : ∀ x ∈ p.space, 0 < w x) : Law Ω where
  space := p.space
  wt x := p.wt x * (w x / p.avg w)
  pos x hx := mul_pos (p.pos x hx) (div_pos (hw _ hx) (p.avg_pos hw))
  total := by
    change p.avg (fun x => w x / p.avg w) = 1
    rw [avg_div,div_self (p.avg_pos hw).ne']

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem draw_tilt (f : Ω → X) {w : Ω → ℝ} (hw : ∀ x ∈ p.space, 0 < w x) (s : Set X) :
    p.draw f s ≤ (p.tilt w hw).draw f s +
      ENNReal.ofReal (2 * √(log (p.avg w) - p.avg (fun x => log (w x)))) := by
  rw [← avg_slack _ hw,draw,draw,mix_eval (p.tilt w hw)]
  exact p.mix_slack (fun x _ => inferInstance)
    (fun x hx => div_pos (hw x hx) (p.avg_pos hw)) s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem below_of_error {m n : ℕ → Measure X} {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ i, ∀ s : Set X, MeasurableSet s →
      m i s ≤ n i s + ENNReal.ofReal (2 * √(e i))) :
    Erdos89.Pencil.Below atTop m n := by
  refine ⟨_,?_,Eventually.of_forall h⟩
  simpa only [Real.sqrt_zero,mul_zero,ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal (he.sqrt.const_mul 2)

end Erdos89.Law

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

structure Posterior (K : Type) [RCLike K] where
  p : Law K
  a : K → ℝ
  pos : ∀ t ∈ p.space, 0 < a t
  b : K
  r : ℝ
  scale : 0 < r

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def angle (b : K) (r : ℝ) (t : K) := r⁻¹ • (t-b)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem angle_inv (b : K) {r : ℝ} (hr : 0 < r) (t : K) :
    b + (↑r:K) * angle b r t = t := by
  rw [angle,← RCLike.real_smul_eq_coe_mul,smul_inv_smul₀ hr.ne',add_sub_cancel]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem angle_pair (b : K) {r : ℝ} (hr : 0 < r) (t u : K) :
    gaugeQ b r t ^ dim K * gaugeQ b r u ^ dim K *
      slopeWt (angle b r t,angle b r u) = ‖t-u‖^(2 * dim K) := by
  have hs : ‖angle b r t - angle b r u‖ = r⁻¹ * ‖t-u‖ := by
    rw [angle,angle,← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr)]
  rw [slopeWt_formula,hs,rootRad_sq,rootRad_sq,gaugeQ_shift _ hr,gaugeQ_shift _ hr]
  simp only [angle,mul_pow,inv_pow,pow_mul]
  have ht : 0 < 1 + ‖r⁻¹ • (t-b)‖^2 := by positivity
  have hu : 0 < 1 + ‖r⁻¹ • (u-b)‖^2 := by positivity
  field_simp
  ring

namespace Posterior

variable (D : Posterior K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def s := angle D.b D.r
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def q := gaugeQ D.b D.r
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def weight (t : K) := D.a t * D.q t ^ dim K
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def B := D.p.avg D.weight
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def coef (t : K) := D.p.wt t * D.a t
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def cross (t u : K) := D.coef t * D.coef u * ‖t-u‖^(2*dim K)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def mass := ∑ t ∈ D.p.space, ∑ u ∈ D.p.space, D.cross t u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem q_pos (t : K) : 0 < D.q t := gaugeQ_pos _ D.scale _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem weight_pos (t : K) (ht : t ∈ D.p.space) : 0 < D.weight t :=
  mul_pos (D.pos t ht) (pow_pos (D.q_pos _) _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem B_pos : 0 < D.B := D.p.avg_pos D.weight_pos

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem coef_pos (t : K) (ht : t ∈ D.p.space) : 0 < D.coef t :=
  mul_pos (D.p.pos _ ht) (D.pos _ ht)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cross_nn {t u : K} (ht : t ∈ D.p.space) (hu : u ∈ D.p.space) :
    0 ≤ D.cross t u :=
  mul_nonneg (mul_nonneg (D.coef_pos _ ht).le (D.coef_pos _ hu).le)
    (pow_nonneg (norm_nonneg _) _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem mass_nn : 0 ≤ D.mass :=
  Finset.sum_nonneg (fun _ ht => Finset.sum_nonneg (fun _ hu => D.cross_nn ht hu))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def original := D.p.draw D.s
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def changed := (D.p.tilt D.weight D.weight_pos).draw D.s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
instance original_prob : IsProbabilityMeasure D.original := Law.draw_prob _ _
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
instance changed_prob : IsProbabilityMeasure D.changed := Law.draw_prob _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def factor := D.B^2 / D.mass
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def pairs := if 0 < D.mass then pairLaw D.changed D.factor
  else Measure.dirac ((0,1) : Row K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem factor_nn : 0 ≤ D.factor := div_nonneg (sq_nonneg _) D.mass_nn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem exact_cross {t u : K} (hm : 0 < D.mass) :
    D.mass * ((D.p.tilt D.weight D.weight_pos).wt t *
      ((D.p.tilt D.weight D.weight_pos).wt u * (D.factor * slopeWt (D.s t,D.s u)))) =
    D.cross t u := by
  have hb := D.B_pos
  have he : D.q t ^ dim K * D.q u ^ dim K * slopeWt (D.s t,D.s u) = ‖t-u‖^(2 * dim K) :=
    angle_pair D.b D.scale _ _
  change D.mass * (D.p.wt t * (D.weight t / D.B) *
    (D.p.wt u * (D.weight u / D.B) * (D.factor * _))) = _
  rw [factor,cross,← he,coef,coef,weight,weight]
  field_simp

end Posterior

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pair_draw (p : Law K) (s : K → K) (a : ℝ) {f : Row K → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂pairLaw (p.draw s) a =
      ∑ t ∈ p.space, ENNReal.ofReal (p.wt t) * ∑ u ∈ p.space, ENNReal.ofReal (p.wt u) *
        (ENNReal.ofReal (a * slopeWt (s t,s u)) * f (s t,s u)) := by
  have hm : Measurable (fun z : Row K => ENNReal.ofReal (a*slopeWt z)) :=
    (measurable_const.mul slopeWt_cont.measurable).ennreal_ofReal
  rw [pairLaw,lintegral_withDensity_eq_lintegral_mul _ hm hf,
    lintegral_prod _ (hm.mul hf).aemeasurable,Law.draw_lintegral]
  simp only [Law.draw_lintegral,Pi.mul_apply]

namespace Posterior

variable (D : Posterior K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cross_zero (hm : D.mass = 0) (t : K) (ht : t ∈ D.p.space)
    (u : K) (hu : u ∈ D.p.space) : D.cross t u = 0 := by
  have hh := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ ht => Finset.sum_nonneg fun _ hu => D.cross_nn ht hu)).mp hm t ht
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ hu => D.cross_nn ht hu)).mp hh u hu

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pairs_expansion {f : Row K → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal D.mass * (∫⁻ z, f z ∂D.pairs) =
    ∑ t ∈ D.p.space, ∑ u ∈ D.p.space, ENNReal.ofReal (D.cross t u) * f (D.s t,D.s u) := by
  by_cases hm : 0 < D.mass
  · let p := D.p.tilt D.weight D.weight_pos
    rw [pairs,if_pos hm,changed,pair_draw _ _ _ hf,Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← mul_assoc,← mul_assoc,← mul_assoc,
      ← ENNReal.ofReal_mul hm.le,← ENNReal.ofReal_mul (mul_nonneg hm.le (p.pos t ht).le),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hm.le (p.pos t ht).le) (p.pos u hu).le)]
    rw [← D.exact_cross hm]
    simp only [p,mul_assoc]
  have he := le_antisymm (le_of_not_gt hm) D.mass_nn
  rw [he,ENNReal.ofReal_zero,zero_mul]
  symm
  exact Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun u hu => by
    rw [D.cross_zero he t ht u hu,ENNReal.ofReal_zero,zero_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pairs_apply {s : Set (Row K)} (hs : MeasurableSet s) :
    ENNReal.ofReal D.mass * D.pairs s =
    ∑ t ∈ D.p.space, ∑ u ∈ D.p.space, ENNReal.ofReal (D.cross t u) *
      s.indicator 1 (D.s t,D.s u) := by
  simpa only [lintegral_indicator hs,Pi.one_apply,setLIntegral_one] using
    D.pairs_expansion (measurable_one.indicator hs)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
instance pairs_prob : IsProbabilityMeasure D.pairs := by
  by_cases hm : 0 < D.mass
  · constructor
    have hh := D.pairs_expansion (f:=(1 : Row K → ℝ≥0∞)) measurable_one
    simp only [Pi.one_apply,lintegral_one,mul_one] at hh
    apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top).mp
    rw [hh,mul_one]
    unfold mass
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ ht =>
      Finset.sum_nonneg fun _ hu => D.cross_nn ht hu)]
    exact Finset.sum_congr rfl fun _ ht =>
      (ENNReal.ofReal_sum_of_nonneg (fun _ hu => D.cross_nn ht hu)).symm
  rw [pairs,if_neg hm]
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pairs_distinct : ∀ᵐ z ∂D.pairs, z.1 ≠ z.2 := by
  by_cases hm : 0 < D.mass
  · rw [ae_iff]
    simp only [ne_eq,not_not]
    apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top).mp
    rw [pairs_apply _ (measurableSet_eq_fun measurable_fst measurable_snd),mul_zero]
    refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun u _ => ?_
    by_cases hs : D.s t = D.s u
    · have he : t = u := by
        rw [← angle_inv D.b D.scale t,← angle_inv D.b D.scale u]
        exact congrArg (fun x => D.b + (↑D.r:K)*x) hs
      have hn : 2 * dim K ≠ 0 := by rcases dim_cases K with h|h <;> omega
      rw [cross,he,sub_self,norm_zero,zero_pow hn,mul_zero,ENNReal.ofReal_zero,zero_mul]
    rw [indicator_of_notMem (show (D.s t,D.s u) ∉ {z : Row K | z.1 = z.2} from hs),mul_zero]
  rw [pairs,if_neg hm]
  simp

end Posterior

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

structure Menu (K : Type) [RCLike K] where
  allows : VolumeTest K → Prop
  err : ℝ
  pos : 0 < err
  base : ∃ T, allows T ∧ ∀ u : Row K, rowSq u = 1 → -err ≤ T.gain u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Exhausts (A : ℕ → Menu K) :=
  Tendsto (fun i => (A i).err) atTop (𝓝 0) ∧ ∀ T, ∀ᶠ i in atTop, (A i).allows T

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Exhausts.comp {A : ℕ → Menu K} (h : Exhausts A)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : Exhausts (A ∘ φ) :=
  ⟨h.1.comp hφ,fun T => hφ.eventually (h.2 T)⟩

structure ChartTest (K : Type) [RCLike K] where
  b : K
  r : ℝ
  scale : 0 < r
  T : VolumeTest K

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def ChartTest.score (U : ChartTest K) (t : K) :=
  2 * U.T.value (angle U.b U.r t) + log (beta K+1)/2 - log (gaugeQ U.b U.r t ^ dim K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def ChartTest.Valid (U : ChartTest K) (A : Menu K) (L : ℝ) :=
  ‖U.b‖ ≤ L^15 ∧ U.r ≤ L^15 ∧ U.r⁻¹ ≤ L^15 ∧ A.allows U.T

namespace Posterior

variable (D : Posterior K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def award (T : VolumeTest K) := D.p.avg (fun t => T.value (D.s t))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def test (T : VolumeTest K) : ChartTest K := ⟨D.b,D.r,D.scale,T⟩

structure Chosen (A : Menu K) (T : VolumeTest K) : Prop where
  ok : A.allows T
  floor : -A.err ≤ D.award T
  good : ∀ U, A.allows U → min 1 (D.award U) ≤ D.award T + A.err

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem choose (A : Menu K) : ∃ T, D.Chosen A T := by
  obtain ⟨B,hB,hb⟩ := A.base
  have hh : -A.err ≤ D.award B := D.p.le_avg fun _ _ => hb _ (unitDir_sq _)
  let s := (fun T => min 1 (D.award T)) '' {T | A.allows T}
  have hs : s.Nonempty := ⟨_,B,hB,rfl⟩
  have hb' : BddAbove s := by
    refine ⟨1,?_⟩
    rintro _ ⟨T,_,rfl⟩
    exact min_le_left _ _
  obtain ⟨_,⟨T,hT,rfl⟩,ht⟩ := exists_lt_of_lt_csSup hs (sub_lt_self _ A.pos)
  have hu (U) (hU : A.allows U) : min 1 (D.award U) ≤ D.award T + A.err := by
    have he : min 1 (D.award U) ≤ sSup s := le_csSup hb' ⟨U,hU,rfl⟩
    linarith only [he,ht,min_le_right (1:ℝ) (D.award T)]
  rcases le_total (D.award B) (D.award T) with hk|hk
  · exact ⟨T,hT,hh.trans hk,hu⟩
  exact ⟨B,hB,hh,fun U hU => (hu U hU).trans (add_le_add_left hk _)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def jensen := log D.B - D.p.avg (fun t => log (D.weight t))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def target := D.B^2 / (beta K+1)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def defect (A : Menu K) (L : ℝ) (T : VolumeTest K) := D.mass + L⁻¹ - 1 +
  2*D.p.avg (fun t => (D.test T).score t - log (D.a t)) + 4*A.err

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem jensen_nn : 0 ≤ D.jensen := sub_nonneg.mpr
  (D.p.log_mean D.B_pos D.weight_pos le_rfl)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem target_pos : 0 < D.target :=
  div_pos (sq_pos_of_pos D.B_pos) (by linarith [beta_pos K])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem score_eq (T : VolumeTest K) :
    D.p.avg (fun t => (D.test T).score t - log (D.a t)) =
      2*D.award T + log (beta K+1)/2 - D.p.avg (fun t => log (D.weight t)) := by
  rw [award,← D.p.avg_mul,← D.p.avg_const (log (beta K+1)/2),
    ← D.p.avg_add,← D.p.avg_sub]
  apply D.p.avg_congr
  intro t ht
  rw [weight,log_mul (D.pos t ht).ne' (pow_pos (D.q_pos _) _).ne']
  unfold test ChartTest.score s q
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem split_defect (A : Menu K) (L : ℝ) (T : VolumeTest K) :
    D.defect A L T = (D.mass + L⁻¹ - D.target) + Law.slack D.target +
      2*D.jensen + 4*(D.award T + A.err) := by
  have hp : 0 < beta K+1 := by linarith [beta_pos K]
  rw [defect,score_eq,jensen,Law.slack,target,
    log_div (sq_pos_of_pos D.B_pos).ne' hp.ne',log_pow]
  push_cast
  ring

end Posterior

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

namespace Posterior

variable {D : Posterior K} {A : Menu K} {L : ℝ} {T : VolumeTest K}

structure Fit (D : Posterior K) (A : Menu K) (L : ℝ) (T : VolumeTest K) : Prop where
  valid : (D.test T).Valid A L
  chosen : D.Chosen A T
  balanced : D.target ≤ D.mass + L⁻¹

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Fit.parts (h : D.Fit A L T) :
    D.mass + L⁻¹ - D.target ≤ D.defect A L T ∧ Law.slack D.target ≤ D.defect A L T ∧
    D.jensen ≤ D.defect A L T ∧ D.award T + A.err ≤ D.defect A L T := by
  rw [split_defect]
  have h₁ := h.balanced
  have h₂ := Law.slack_nn D.target_pos
  have h₃ := D.jensen_nn
  have h₄ := h.chosen.floor
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Fit.nn (h : D.Fit A L T) : 0 ≤ D.defect A L T := D.jensen_nn.trans h.parts.2.2.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Fit.compete (h : D.Fit A L T) (U : VolumeTest K) (hU : A.allows U) :
    min 1 (D.award U) ≤ D.defect A L T :=
  (h.chosen.good _ hU).trans h.parts.2.2.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem fit_exists (A : Menu K) (p : Law K) (a : K → ℝ) (hL : 100 ≤ L)
    (hp : ∀ t ∈ p.space, 0 < a t) (ha : ∀ t ∈ p.space, a t ≤ L)
    (hr : ∀ t ∈ p.space, ‖t‖ ≤ L) :
    ∃ (D : Posterior K) (T : VolumeTest K), D.p = p ∧ D.a = a ∧ D.Fit A L T := by
  let C : Cloud K K := ⟨p.space,fun t => p.wt t * a t,id⟩
  have hc : C.Bounded L := by
    refine ⟨hL,fun t ht => mul_nonneg (p.pos t ht).le (hp t ht).le,?_,hr⟩
    simpa only [Cloud.total,C,mul_one,Law.avg] using p.avg_le ha
  obtain ⟨b,r,hr,hb,hr₁,hr₂,hc'⟩ := hc.center
  let D : Posterior K := ⟨p,a,hp,b,r,hr⟩
  obtain ⟨T,hT⟩ := D.choose A
  refine ⟨D,T,rfl,rfl,⟨hb,hr₁,hr₂,hT.ok⟩,hT,?_⟩
  have hs : C.cost b r = D.B := by
    simp only [Cloud.cost,Cloud.total,C,id,Posterior.B,Law.avg,D,weight,q,mul_assoc]
  have hm : C.pairCost = D.mass := by
    simp only [Cloud.pairCost,Cloud.total,C,id,Posterior.mass,D,cross,coef,
      Finset.mul_sum,mul_assoc]
  rw [hs,hm,mul_comm (beta K+1)] at hc'
  exact (div_le_iff₀ (by linarith [beta_pos K] : 0 < beta K+1)).mpr hc'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem shortage_bound (h : D.Fit A L T) (hL : 0 < L) :
    Law.shortage D.mass ≤ 2*√(D.defect A L T) + L⁻¹ := by
  have he := (Law.shortage_sq D.target_pos).trans
    (mul_le_mul_of_nonneg_left h.parts.2.1 (by norm_num))
  have hs : Law.shortage D.target ≤ 2*√(D.defect A L T) :=
    le_of_sq_le_sq (by rw [mul_pow,sq_sqrt h.nn]; norm_num; exact he) (by positivity)
  refine max_le ?_ (by positivity)
  linarith only [h.balanced,Law.add_shortage D.target,hs]

end Posterior

end Erdos89.Pencil

end
end


/- UniformGap -/
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

namespace Posterior

variable {D : ℕ → Posterior K} {A : ℕ → Menu K} {L : ℕ → ℝ} {T : ℕ → VolumeTest K}

structure Tight (D : ℕ → Posterior K) (A : ℕ → Menu K)
    (L : ℕ → ℝ) (T : ℕ → VolumeTest K) : Prop where
  fit : ∀ i, (D i).Fit (A i) (L i) (T i)
  cap : Tendsto L atTop atTop
  tests : Exhausts A
  loss : Tendsto (fun i => (D i).defect (A i) (L i) (T i)) atTop (𝓝 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Tight.sharp (h : Tight D A L T) : SharpTests (fun i => (D i).original) := by
  intro U ε hε
  filter_upwards [h.tests.2 U,h.loss.eventually_lt_const (lt_min one_pos hε)] with i hi hl
  rw [original,Law.draw_integral]
  have hh := ((h.fit i).compete U hi).trans_lt hl
  rcases lt_min_iff.mp hh with ⟨h₁,h₂⟩
  exact le_of_lt (by
    change (D i).award U < ε
    rw [min_eq_right ((min_lt_iff.mp h₁).resolve_left (lt_irrefl _)).le] at h₂
    exact h₂)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Tight.below (h : Tight D A L T) :
    Below atTop (fun i => (D i).original) (fun i => (D i).changed) := by
  have hj : Tendsto (fun i => (D i).jensen) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.loss
      (fun i => (D i).jensen_nn) (fun i => (h.fit i).parts.2.2.1)
  exact Law.below_of_error hj fun i s _ => (D i).p.draw_tilt _ (D i).weight_pos s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Tight.target (h : Tight D A L T) :
    Tendsto (fun i => (D i).target) atTop (𝓝 1) :=
  Law.slack_tendsto (fun i => (D i).target_pos)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.loss
      (fun i => Law.slack_nn (D i).target_pos) (fun i => (h.fit i).parts.2.1))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Tight.mass (h : Tight D A L T) : Tendsto (fun i => (D i).mass) atTop (𝓝 1) := by
  have he : Tendsto (fun i => (D i).mass + (L i)⁻¹ - (D i).target) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.loss
      (fun i => sub_nonneg.mpr (h.fit i).balanced) (fun i => (h.fit i).parts.1)
  simpa only [sub_add_cancel,add_sub_cancel_right,zero_add,sub_zero,Function.comp_apply] using
    (he.add h.target).sub (tendsto_inv_atTop_zero.comp h.cap)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Tight.factors (h : Tight D A L T) :
    Tendsto (fun i => (D i).factor) atTop (𝓝 (beta K+1)) := by
  have hp : beta K+1 ≠ 0 := by linarith [beta_pos K]
  have ht := (h.target.mul_const (beta K+1)).div h.mass one_ne_zero
  rw [one_mul,div_one] at ht
  apply ht.congr'
  filter_upwards with i
  simp only [Pi.div_apply,Posterior.target,div_mul_cancel₀ _ hp,factor]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Tight.converge (h : Tight D A L T) :
    Weak atTop (fun i => (D i).pairs) (reference K (pairFactor K)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.mass.eventually_const_lt zero_lt_one)
  have he (i : ℕ) : (D (i+N)).pairs = pairLaw (D (i+N)).changed (D (i+N)).factor :=
    if_pos (hN _ (Nat.le_add_left _ _))
  have ht := tendsto_add_atTop_nat N
  have hs : SharpTests (fun i => (D (i+N)).original) :=
    fun U ε hε => ht.eventually (h.sharp U ε hε)
  have hw := hs.pair_limit (μ:=fun i => (D (i+N)).changed) (a:=fun i => (D (i+N)).factor)
    (fun i => inferInstance) (fun i => inferInstance) (h.below.comp ht)
    (fun i => (D (i+N)).factor_nn) (h.factors.comp ht) (fun i => he i ▸ (D (i+N)).pairs_prob)
  have hw' : Weak atTop (fun i => (D (i+N)).pairs) (reference K (pairFactor K)) :=
    hw.same (Eventually.of_forall fun i => (he i).symm) (fun i => inferInstance)
  exact ⟨fun _ => inferInstance,hw'.limit,(tendsto_add_atTop_iff_nat N).mp hw'.tendsto⟩

end Posterior

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

variable {Ω : Type}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def outputLaw (m : Measure (Line K)) (D : Posterior K) :=
  (m.prod D.pairs).map evaluate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem evaluate_meas : Measurable (evaluate (K:=K)) := by
  unfold evaluate onLine
  fun_prop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def RawBound (p : Law Ω) (m : Ω → Measure (Line K)) (D : Ω → Posterior K)
    (P : Measure (Label K)) (δ : ℝ) :=
  ∀ s, MeasurableSet s →
    (∑ x ∈ p.space, ENNReal.ofReal (p.wt x * (D x).mass) * outputLaw (m x) (D x) s) ≤
      P.prod P s + ENNReal.ofReal δ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def EndpointBound (μ : Measure (Mat K)) (U V : Mat K →ₗ[ℝ] Row K) (I : ℝ) :=
  ∀ s, MeasurableSet s → μ.map (U.prod V) s ≤ (μ.map U).prod (μ.map V) s +
    ENNReal.ofReal (2*√I)

structure Batch (A : Menu K) (L δ : ℝ) where
  X : Type
  p : Law X
  D : X → Posterior K
  T : X → VolumeTest K
  m : X → Measure (Line K)
  P : Measure (Label K)
  U : Mat K →ₗ[ℝ] Row K
  V : Mat K →ₗ[ℝ] Row K
  I : ℝ
  pos : 0 ≤ I
  fit : ∀ x ∈ p.space, (D x).Fit A L (T x)
  sample : ∀ x ∈ p.space, IsProbabilityMeasure (m x)
  line : ∀ x ∈ p.space, ∀ᵐ a ∂m x, goodLine a
  prob : IsProbabilityMeasure P
  diffuse : Diffuse P
  raw : RawBound p m D P δ
  left : Function.Surjective U
  right : Function.Surjective V
  independent : EndpointBound ((p.mix m).map decode) U V I

namespace Batch

variable {A : Menu K} {L δ : ℝ} (B : Batch A L δ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def err (x : B.X) := (B.D x).defect A L (B.T x)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def loss := B.p.avg B.err + B.I
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def income := B.p.avg (fun x => (B.D x).p.avg (fun t =>
  ((B.D x).test (B.T x)).score t - log ((B.D x).a t)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem err_nn (x : B.X) (hx : x ∈ B.p.space) : 0 ≤ B.err x :=
  (B.fit _ hx).nn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem loss_nn : 0 ≤ B.loss := add_nonneg (B.p.avg_nonneg B.err_nn) B.pos

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem out_prob (x : B.X) (hx : x ∈ B.p.space) :
    IsProbabilityMeasure (outputLaw (B.m x) (B.D x)) := by
  have := B.sample _ hx
  exact map_prob (by infer_instance) evaluate_meas

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem avg_mass (hδ : 0 ≤ δ) :
    B.p.avg (fun x => (B.D x).mass) ≤ 1 + δ := by
  have := B.prob
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_add zero_le_one hδ,ENNReal.ofReal_one,Law.avg,
    ENNReal.ofReal_sum_of_nonneg (fun x hx => mul_nonneg (B.p.pos _ hx).le (B.D x).mass_nn)]
  have hr := B.raw _ MeasurableSet.univ
  rw [measure_univ] at hr
  refine le_trans ?_ hr
  refine Finset.sum_le_sum fun x hx => ?_
  have := B.out_prob x hx
  rw [measure_univ,mul_one]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem loss_bound (hδ : 0 ≤ δ) :
    B.loss ≤ 2*B.income + B.I + δ + L⁻¹ + 4*A.err := by
  unfold loss err Posterior.defect income
  rw [Law.avg_add,Law.avg_add,Law.avg_sub,Law.avg_add,Law.avg_const,Law.avg_const,Law.avg_mul,
    Law.avg_const]
  linarith only [B.avg_mass hδ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem compare (s : Set (Label K × Label K)) (hs : MeasurableSet s) :
    (experiment B.p B.m (fun x => (B.D x).pairs)).map evaluate s ≤
      B.P.prod B.P s + (ENNReal.ofReal δ +
        ENNReal.ofReal (B.p.avg (fun x => Law.shortage (B.D x).mass))) := by
  rw [experiment,Law.mix_map _ _ evaluate_meas,← add_assoc]
  exact (B.p.mix_deficit B.out_prob (fun x _ => (B.D x).mass_nn) s).trans
    (add_le_add_left (B.raw s hs) _)

end Batch

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

namespace Batch

variable {A : ℕ → Menu K} {L δ : ℕ → ℝ}
    {B : ∀ i, Batch (A i) (L i) (δ i)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem small (h : Tendsto (fun i => (B i).loss) atTop (𝓝 0)) :
    Law.SmallMean (fun i => (B i).p) (fun i => (B i).err) :=
  ⟨fun i => (B i).err_nn,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun i => (B i).p.avg_nonneg (B i).err_nn)
      (fun i => le_add_of_nonneg_right (B i).pos)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem shortage_limit (h : Tendsto (fun i => (B i).loss) atTop (𝓝 0))
    (hL : Tendsto L atTop atTop) (hA : Exhausts A) :
    Tendsto (fun i => (B i).p.avg (fun x => Law.shortage ((B i).D x).mass)) atTop (𝓝 0) := by
  apply (small h).test (f:=fun i x => Law.shortage ((B i).D x).mass) zero_le_one
  · intro i x _
    rw [abs_of_nonneg (Law.shortage_nn _)]
    exact max_le (sub_le_self _ ((B i).D x).mass_nn) zero_le_one
  intro φ hφ x hx he
  have ht : Posterior.Tight (fun i => (B (φ i)).D (x i)) (A ∘ φ) (L ∘ φ)
      (fun i => (B (φ i)).T (x i)) :=
    ⟨fun i => (B (φ i)).fit _ (hx i),hL.comp hφ,hA.comp hφ,he⟩
  simpa only [Law.shortage,sub_self,max_self] using
    ((tendsto_const_nhds (x:=(1:ℝ))).sub ht.mass).max (tendsto_const_nhds (x:=(0:ℝ)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem atSmall (hL : Tendsto L atTop atTop) (hA : Exhausts A) :
    Law.AtSmall (fun i => (B i).p) (fun i => (B i).err)
      (fun i x => ((B i).D x).pairs) (reference K (pairFactor K)) := by
  intro φ hφ x hx he
  exact Posterior.Tight.converge (A:=A ∘ φ) (L:=L ∘ φ) (D:=fun i => (B (φ i)).D (x i))
    (T:=fun i => (B (φ i)).T (x i))
    ⟨fun i => (B (φ i)).fit _ (hx i),hL.comp hφ,hA.comp hφ,he⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem limit_prob (h : Tendsto (fun i => (B i).loss) atTop (𝓝 0))
    (hL : Tendsto L atTop atTop) (hA : Exhausts A) :
    IsProbabilityMeasure (reference K (pairFactor K)) := by
  have hx (i) : ∃ x ∈ (B i).p.space, (B i).err x ≤ (B i).p.avg (B i).err := by
    by_contra! hc
    have hh := (B i).p.avg_pos (w:=fun x => (B i).err x - (B i).p.avg (B i).err)
      (fun _ hx => sub_pos.mpr (hc _ hx))
    rw [Law.avg_sub,Law.avg_const,sub_self] at hh
    exact lt_irrefl _ hh
  choose x hx he using hx
  have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (small h).small (fun i => (B i).err_nn _ (hx i)) he
  exact (atSmall (B:=B) hL hA id tendsto_id x hx ht).limit

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem impossible (h : Tendsto (fun i => (B i).loss) atTop (𝓝 0))
    (hL : Tendsto L atTop atTop) (hA : Exhausts A) (hδ : Tendsto δ atTop (𝓝 0)) : False := by
  have := limit_prob h hL hA
  refine finite_gap (pairFactor_reg K) (atSmall (B:=B) hL hA) (small h)
    (fun i => (B i).sample) (fun _ _ _ => inferInstance) (fun i => (B i).line)
    (fun _ _ _ => Posterior.pairs_distinct _) (fun i => (B i).prob)
    (fun i => (B i).diffuse) ?_ (fun i => (B i).left) (fun i => (B i).right) ?_
  · refine ⟨_,?_,Eventually.of_forall fun i => (B i).compare⟩
    simpa only [ENNReal.ofReal_zero,add_zero] using (ENNReal.tendsto_ofReal hδ).add
      (ENNReal.tendsto_ofReal (shortage_limit h hL hA))
  have hi : Tendsto (fun i => (B i).I) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun i => (B i).pos) (fun i => le_add_of_nonneg_left ((B i).p.avg_nonneg (B i).err_nn))
  exact Law.below_of_error hi (fun i => (B i).independent)

end Batch

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem batch_gap {A : ℕ → Menu K} {L δ : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (hA : Exhausts A) (hδ : Tendsto δ atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
      ∀ B : Batch (A i) (L i) (δ i), c ≤ B.loss := by
  simp only [eventually_atTop]
  by_contra! hc
  choose φ hφ B hB using fun j : ℕ => hc (1/((j:ℝ)+1)) (by positivity) j
  have ht := tendsto_atTop_mono hφ tendsto_id
  have he := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)) (fun i => (B i).loss_nn)
    (fun i => (hB i).le)
  exact Batch.impossible (A:=A ∘ φ) (L:=L ∘ φ) (δ:=δ ∘ φ) (B:=B)
    he (hL.comp ht) (hA.comp ht) (hδ.comp ht)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem income_gap {A : ℕ → Menu K} {L δ : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (hA : Exhausts A) (hδ : Tendsto δ atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, 0 ≤ δ i →
      ∀ B : Batch (A i) (L i) (δ i), c ≤ B.income + B.I / 2 := by
  obtain ⟨c,hc,h⟩ := batch_gap hL hA hδ
  have he : Tendsto (fun i => δ i + (L i)⁻¹ + 4*(A i).err) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero,add_zero] using
      (hδ.add (tendsto_inv_atTop_zero.comp hL)).add (hA.1.const_mul 4)
  refine ⟨c/4,by positivity,?_⟩
  filter_upwards [h,he.eventually_lt_const (half_pos hc)] with i hi he' hd B
  linarith only [hi B,B.loss_bound hd,he']

end Erdos89.Pencil

end
end


/- NormalizeLabels -/
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def graphPair (t u : K) (z : Mat K) : Label K × Label K :=
  ((t,normal t z),(u,normal u z))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem graphPair_meas (t u : K) : Measurable (graphPair t u) := by
  unfold graphPair
  simp only [normal_apply]
  fun_prop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Posterior.frame (D : Posterior K) (z : Mat K) : Line K :=
  ((D.b,normal D.b z), (↑D.r,-((↑D.r:K) • z.1)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Posterior.frame_meas (D : Posterior K) : Measurable D.frame := by
  unfold frame
  simp only [normal_apply]
  fun_prop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Posterior.frame_line (D : Posterior K) (z : Mat K) : goodLine (D.frame z) :=
  RCLike.ofReal_ne_zero.mpr D.scale.ne'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Posterior.frame_decode (D : Posterior K) (z : Mat K) : decode (D.frame z) = z := by
  have hn := RCLike.ofReal_ne_zero (K:=K) |>.mpr D.scale.ne'
  simp only [decode,frame,normal_apply,neg_smul,smul_neg,neg_neg,inv_smul_smul₀ hn,sub_add_cancel]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Posterior.frame_at (D : Posterior K) (z : Mat K) (t : K) :
    onLine (D.frame z) (D.s t) = (t,normal t z) := by
  have ht : D.b + D.s t * (↑D.r:K) = t := by
    rw [mul_comm]; exact angle_inv _ D.scale _
  simp only [onLine,frame,Prod.mk_add_mk,Prod.smul_mk,smul_eq_mul,ht,
    smul_neg,smul_smul,normal_apply]
  conv_rhs => rhs; rw [← ht,add_smul]
  congr 1
  abel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def cellLine (D : Posterior K) (E : Set (Mat K)) : Measure (Line K) :=
  (volume.restrict E).map D.frame

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cellLine_prob (D : Posterior K) {E : Set (Mat K)} (h : volume E = 1) :
    IsProbabilityMeasure (cellLine D E) :=
  map_prob ⟨by rwa [Measure.restrict_apply_univ]⟩ D.frame_meas

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cellLine_regular (D : Posterior K) (E : Set (Mat K)) :
    ∀ᵐ a ∂cellLine D E, goodLine a := by
  simp only [goodLine]
  rw [cellLine,ae_map_iff D.frame_meas.aemeasurable
    (isOpen_ne_fun continuous_snd.fst continuous_const).measurableSet]
  exact Eventually.of_forall D.frame_line

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cellLine_decode (D : Posterior K) (E : Set (Mat K)) :
    (cellLine D E).map decode = volume.restrict E := by
  have hm : Measurable (decode (K:=K)) := by unfold decode; fun_prop
  have he : decode ∘ D.frame = id := funext D.frame_decode
  rw [cellLine,Measure.map_map hm D.frame_meas,he,Measure.map_id]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cell_expansion (D : Posterior K) (E : Set (Mat K))
    {s : Set (Label K × Label K)} (hs : MeasurableSet s) :
    ENNReal.ofReal D.mass * outputLaw (cellLine D E) D s =
      ∑ t ∈ D.p.space, ∑ u ∈ D.p.space, ENNReal.ofReal (D.cross t u) *
        volume.restrict E (graphPair t u ⁻¹' s) := by
  have : SFinite (cellLine D E) := by unfold cellLine; infer_instance
  rw [outputLaw,Measure.map_apply evaluate_meas hs,Measure.prod_apply_symm (evaluate_meas hs),
    D.pairs_expansion (measurable_measure_prodMk_right (evaluate_meas hs))]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_
  rw [cellLine,Measure.map_apply D.frame_meas
    (measurable_prodMk_right (evaluate_meas hs))]
  have he : (fun z => evaluate (D.frame z,D.s t,D.s u)) = graphPair t u := by
    ext1 z
    rw [evaluate,D.frame_at,D.frame_at,graphPair]
  rw [← preimage_comp,← preimage_comp]
  exact congrArg (fun f => ENNReal.ofReal (D.cross t u) * volume.restrict E (f ⁻¹' s)) he

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

structure LabelDensity (K : Type) [RCLike K] where
  slopes : Finset K
  f : K → Row K → ℝ≥0∞
  meas : ∀ t, Measurable (f t)
  finite : ∀ t, (∫⁻ x, f t x) < ∞

namespace LabelDensity

variable (R : LabelDensity K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def sliceLaw (t : K) := (volume.withDensity (R.f t)).map (Prod.mk t)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def labelLaw := ∑ t ∈ R.slopes, R.sliceLaw t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
instance finite_slice (t : K) : IsFiniteMeasure (R.sliceLaw t) := by
  have := isFiniteMeasure_withDensity (R.finite t).ne
  unfold sliceLaw
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
instance finite_label : IsFiniteMeasure R.labelLaw := by
  unfold labelLaw
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem total :
    R.labelLaw univ = ∑ t ∈ R.slopes, ∫⁻ x, R.f t x := by
  simp only [labelLaw,Measure.finsetSum_apply,sliceLaw,
    Measure.map_apply measurable_prodMk_left MeasurableSet.univ,preimage_univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem diffuse : Diffuse R.labelLaw := by
  intro s hs ha
  rw [labelLaw,Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro t _
  rw [sliceLaw,Measure.map_apply measurable_prodMk_left hs]
  apply withDensity_absolutelyContinuous _ _
  simpa only [ae_iff,not_not] using! ha t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem iid {s : Set (Label K × Label K)} (hs : MeasurableSet s) :
    R.labelLaw.prod R.labelLaw s =
      ∑ t ∈ R.slopes, ∑ u ∈ R.slopes, (R.sliceLaw t).prod (R.sliceLaw u) s := by
  rw [Measure.prod_apply hs]
  unfold labelLaw
  rw [lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Measure.prod_apply hs,Measure.prod_apply_symm hs,lintegral_finsetSum_measure]
  exact Finset.sum_congr rfl fun u _ => (Measure.prod_apply_symm hs).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def pairMap (t u : K) : Measure (Mat K) :=
  volume.withDensity (fun z => jac t u * (R.f t (normal t z) * R.f u (normal u z)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pair_density {t u : K} (h : t ≠ u) :
    (R.pairMap t u).map (offsets t u) =
      (volume.withDensity (R.f t)).prod (volume.withDensity (R.f u)) := by
  rw [prod_withDensity (R.meas t) (R.meas u)]
  have hw : Measurable (fun x : Mat K => R.f t x.1 * R.f u x.2) :=
    ((R.meas t).comp measurable_fst).mul ((R.meas u).comp measurable_snd)
  have he := pull_density (offsets_preserve h) hw
  rw [withDensity_smul_measure,← withDensity_smul _
    (hw.comp (offsets_cont _ _).measurable)] at he
  exact he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pair_le (t u : K) {s : Set (Label K × Label K)} (hs : MeasurableSet s) :
    R.pairMap t u (graphPair t u ⁻¹' s) ≤ (R.sliceLaw t).prod (R.sliceLaw u) s := by
  by_cases h : t = u
  · have hn : 2*dim K ≠ 0 := by rcases dim_cases K with h|h <;> omega
    simp [pairMap,h,jac,hn]
  have := isFiniteMeasure_withDensity (R.finite t).ne
  have := isFiniteMeasure_withDensity (R.finite u).ne
  have hm : Measurable (Prod.map (Prod.mk t) (Prod.mk u) : Mat K → Label K × Label K) :=
    measurable_prodMk_left.prodMap measurable_prodMk_left
  rw [sliceLaw,sliceLaw,Measure.map_prod_map _ _ measurable_prodMk_left measurable_prodMk_left,
    ← R.pair_density h,Measure.map_apply hm hs,
    Measure.map_apply (offsets_cont _ _).measurable (hm hs)]
  exact le_rfl

end LabelDensity

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

variable {Ω : Type}

structure Cells (Ω : Type) (K : Type) [RCLike K] where
  box : Ω → Set (Mat K)
  meas : ∀ y, MeasurableSet (box y)
  unit : ∀ y, volume (box y) = 1
  disjoint : ∀ ⦃y z⦄, y ≠ z → Disjoint (box y) (box z)

namespace Cells

variable (C : Cells Ω K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def lines (D : Ω → Posterior K) (y : Ω) := cellLine (D y) (C.box y)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem lines_prob (D : Ω → Posterior K) (y : Ω) : IsProbabilityMeasure (C.lines D y) :=
  cellLine_prob _ (C.unit y)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def cloud (p : Law Ω) := p.mix (fun y => volume.restrict (C.box y))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cloud_eq (p : Law Ω) (D : Ω → Posterior K) :
    (p.mix (C.lines D)).map decode = C.cloud p := by
  have hm : Measurable (decode (K:=K)) := by unfold decode; fun_prop
  rw [Law.mix_map _ _ hm]
  exact p.mix_congr fun x _ => cellLine_decode _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cell_sum (S : Finset Ω) (μ : Measure (Mat K)) {s : Set (Mat K)} (hs : MeasurableSet s) :
    ∑ y ∈ S, μ (s ∩ C.box y) ≤ μ s := by
  have hd : (S : Set Ω).PairwiseDisjoint (fun y => s ∩ C.box y) :=
    fun _ _ _ _ hn => (C.disjoint hn).mono inter_subset_right inter_subset_right
  rw [← measure_biUnion_finset hd (fun y _ => hs.inter (C.meas y))]
  exact measure_mono (iUnion₂_subset fun _ _ => inter_subset_left)

end Cells

namespace LabelDensity

variable (R : LabelDensity K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Covers (D : Posterior K) (E : Set (Mat K)) (w : ℝ) :=
  D.p.space ⊆ R.slopes ∧ ∀ t ∈ D.p.space, ∀ z ∈ E,
    ENNReal.ofReal (Real.sqrt w * D.coef t) ≤ R.f t (normal t z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem factor_le {D : Posterior K} {E : Set (Mat K)} {w : ℝ}
    (h : R.Covers D E w) (hw : 0 < w) {t u : K} (ht : t ∈ D.p.space) (hu : u ∈ D.p.space)
    {z : Mat K} (hz : z ∈ E) :
    ENNReal.ofReal w * ENNReal.ofReal (D.cross t u) ≤
      jac t u * (R.f t (normal t z) * R.f u (normal u z)) := by
  refine le_trans ?_ (mul_le_mul_right (mul_le_mul' (h.2 t ht _ hz) (h.2 u hu _ hz)) _)
  rw [jac,← ENNReal.ofReal_mul hw.le,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (D.coef_pos _ ht).le),
    ← ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) _)]
  apply le_of_eq
  congr 1
  unfold Posterior.cross
  linear_combination -D.coef t * D.coef u * ‖t-u‖^(2*dim K) * (Real.sq_sqrt hw.le)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cell_le {D : Posterior K} {E : Set (Mat K)} {w : ℝ}
    (h : R.Covers D E w) (hE : MeasurableSet E) (hw : 0 < w)
    {s : Set (Label K × Label K)} (hs : MeasurableSet s) :
    ENNReal.ofReal (w*D.mass) * outputLaw (cellLine D E) D s ≤
      ∑ t ∈ R.slopes, ∑ u ∈ R.slopes, R.pairMap t u (graphPair t u ⁻¹' s ∩ E) := by
  rw [ENNReal.ofReal_mul hw.le,mul_assoc,cell_expansion D E hs,Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset h.1)
  refine Finset.sum_le_sum fun t ht => ?_
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset h.1)
  refine Finset.sum_le_sum fun u hu => ?_
  have hm := graphPair_meas t u hs
  rw [Measure.restrict_apply hm,← mul_assoc,pairMap,withDensity_apply _ (hm.inter hE),
    ← setLIntegral_const]
  apply setLIntegral_mono' (hm.inter hE)
  exact fun z hz => R.factor_le h hw ht hu hz.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cells_le {D : Ω → Posterior K} {C : Cells Ω K} {p : Law Ω}
    (h : ∀ y ∈ p.space, R.Covers (D y) (C.box y) (p.wt y))
    {s : Set (Label K × Label K)} (hs : MeasurableSet s) :
    (∑ y ∈ p.space, ENNReal.ofReal (p.wt y * (D y).mass) *
      outputLaw (C.lines D y) (D y) s) ≤ R.labelLaw.prod R.labelLaw s := by
  refine (Finset.sum_le_sum fun y hy =>
    R.cell_le (h y hy) (C.meas y) (p.pos y hy) hs).trans ?_
  rw [R.iid hs,Finset.sum_comm]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun u _ => (C.cell_sum _ _ (graphPair_meas _ _ hs)).trans
    (R.pair_le t u hs)

end LabelDensity

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

namespace LabelDensity

variable {Ω : Type} {R : LabelDensity K} {H δ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem normalize (hc : R.labelLaw univ = ENNReal.ofReal H) (hp : 0 < H) :
    ∃ P : Measure (Label K), IsProbabilityMeasure P ∧ Diffuse P ∧
      R.labelLaw = ENNReal.ofReal H • P := by
  have hn := (ENNReal.ofReal_pos.mpr hp).ne'
  refine ⟨(ENNReal.ofReal H)⁻¹ • R.labelLaw,⟨?_⟩,?_,?_⟩
  · rw [Measure.smul_apply,smul_eq_mul,hc,ENNReal.inv_mul_cancel hn ENNReal.ofReal_ne_top]
  · intro s hs hh
    rw [Measure.smul_apply,R.diffuse s hs hh,smul_zero]
  rw [smul_smul,ENNReal.mul_inv_cancel hn ENNReal.ofReal_ne_top,one_smul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem raw_bound {D : Ω → Posterior K} {C : Cells Ω K} {p : Law Ω}
    (h : ∀ y ∈ p.space, R.Covers (D y) (C.box y) (p.wt y))
    (hc : R.labelLaw univ = ENNReal.ofReal H) (hp : 0 < H)
    (hd : H^2 ≤ 1+δ) (hδ : 0 ≤ δ) :
    ∃ P : Measure (Label K), IsProbabilityMeasure P ∧ Diffuse P ∧
      RawBound p (C.lines D) D P δ := by
  obtain ⟨P,hP,hf,he⟩ := normalize hc hp
  refine ⟨P,hP,hf,?_⟩
  intro s hs
  refine (R.cells_le h hs).trans ?_
  have : IsFiniteMeasure (ENNReal.ofReal H • P) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  rw [he,Measure.prod_smul_left,Measure.prod_smul_right,
    Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,← mul_assoc,
    ← ENNReal.ofReal_mul hp.le,← sq]
  refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal hd) _).trans ?_
  rw [ENNReal.ofReal_add zero_le_one hδ,ENNReal.ofReal_one,add_mul,one_mul]
  exact add_le_add_right (mul_le_of_le_one_right bot_le prob_le_one) _

end LabelDensity

variable {Ω : Type} {A : Menu K} {L δ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def BlockGap (A : Menu K) (L δ c : ℝ) :=
  ∀ B : Batch A L δ, c ≤ B.income + B.I/2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem BlockGap.cells {c : ℝ} (h : BlockGap A L δ c)
    {p : Law Ω} {C : Cells Ω K} {R : LabelDensity K}
    {D : Ω → Posterior K} {T : Ω → VolumeTest K}
    (ht : ∀ y ∈ p.space, (D y).Fit A L (T y))
    (hm : ∀ y ∈ p.space, R.Covers (D y) (C.box y) (p.wt y))
    {H : ℝ} (hc : R.labelLaw univ = ENNReal.ofReal H) (hp : 0 < H)
    (hd : H^2 ≤ 1+δ) (hδ : 0 ≤ δ)
    {U V : Mat K →ₗ[ℝ] Row K} (hu : Function.Surjective U) (hv : Function.Surjective V)
    {I : ℝ} (hi : 0 ≤ I) (he : EndpointBound (C.cloud p) U V I) :
    c ≤ p.avg (fun y => (D y).p.avg (fun t =>
      ((D y).test (T y)).score t - Real.log ((D y).a t))) + I/2 := by
  obtain ⟨P,hP,hf,hr⟩ := LabelDensity.raw_bound hm hc hp hd hδ
  rw [← C.cloud_eq p D] at he
  exact h ⟨Ω,p,D,T,C.lines D,P,U,V,I,hi,ht,fun y _ => C.lines_prob D y,
    fun _ _ => cellLine_regular _ _,hP,hf,hr,hu,hv,he⟩

end Erdos89.Pencil

end
end
