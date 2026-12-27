import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z19LawSign
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z18Triples

section PartEchoCost
noncomputable section
namespace Twist
open Osc MeasureTheory Set Real
variable {L R q t u v : ℝ} {b : Base}

lemma echo_price (n : ℕ) : ∃ N : ℝ, ∀ R : ℝ, N ≤ R → R*‖echo n (2*R)‖ ≤ 1/128 := by
  obtain ⟨C,hc⟩ := echo_drop n
  refine ⟨max 1 (128*C), fun R h => ?_⟩
  have hp : 0 < R := zero_lt_one.trans_le ((le_max_left ..).trans h)
  have he := hc (2*R)
  rw [sq_abs] at he
  apply (mul_le_mul_iff_left₀ hp).mp
  nlinarith [(le_max_right ..).trans h, mul_nonneg (sq_nonneg R) (norm_nonneg (echo n (2*R)))]

lemma edgeAvg_price : ∃ N : ℝ, ∀ R : ℝ, N ≤ R → |edgeAvg R| ≤ 1/64 := by
  obtain ⟨M,hm⟩ := echo_price 1
  obtain ⟨N,hn⟩ := echo_price 2
  refine ⟨max 1 (max M N),fun R h => ?_⟩
  obtain ⟨hl,ht⟩ := max_le_iff.mp h
  obtain ⟨hx,hy⟩ := max_le_iff.mp ht
  have hp := zero_le_one.trans hl
  rw [edgeAvg_echo]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_nonneg hp,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he := (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) hp).trans (hm R hx)
  have hf := (Complex.abs_re_le_norm _).trans
    ((le_mul_of_one_le_left (norm_nonneg _) hl).trans (hn R hy))
  linarith
end Twist
end
end PartEchoCost

section PartBumpMass
noncomputable section
namespace Twist
open Osc MeasureTheory Set Real
variable {L R q t u v : ℝ} {b : Base}

lemma bump_mass : 1/4 ≤ ∫ v in Icc (1:ℝ) 2, bump v := by
  have hs : Icc (11/8:ℝ) (13/8) ⊆ Icc 1 2 :=
    Icc_subset_Icc (by norm_num) (by norm_num)
  refine le_trans ?_ (setIntegral_mono_set bump.continuous.integrableOn_Icc
    (Filter.Eventually.of_forall fun _ => bump.nonneg) (Filter.Eventually.of_forall hs))
  have he (v) (hv : v ∈ Icc (11/8:ℝ) (13/8)) : bump v = 1 := by
    apply bump.one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq]
    change |v-3/2| ≤ 1/8
    exact abs_le.mpr ⟨by linarith [hv.1],by linarith [hv.2]⟩
  rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ => (1:ℝ)) he,setIntegral_const]
  norm_num [volume_real_Icc]
end Twist
end
end PartBumpMass

section PartTotalSign
noncomputable section
namespace Twist
open Osc MeasureTheory Set Real
variable {L R q t u v : ℝ} {b : Base}

lemma whole_net (h : 2 ≤ R) :
    1/32 ≤ totalSign R-edgeAvg R ∧ totalSign R-edgeAvg R ≤ 4 := by
  obtain ⟨hi,he⟩ := whole_cost R
  have hu := edgeAvg_int R
  rw [he,edgeAvg,← integral_sub hi hu]
  constructor
  · have hh : 1/32 ≤ ∫ v in Icc (1:ℝ) 2, bump v * (1/8) := by
      rw [integral_mul_const]
      linarith [bump_mass]
    apply hh.trans
    apply setIntegral_mono_on (bump.continuous.integrableOn_Icc.mul_const _)
      (hi.sub hu) measurableSet_Icc
    intro v hv
    rw [Pi.sub_apply,← mul_sub]
    exact mul_le_mul_of_nonneg_left (whole_box h hv).1 bump.nonneg
  apply (le_abs_self _).trans
  apply unit_real
  intro v hv
  rw [← mul_sub,abs_mul,abs_of_nonneg bump.nonneg,
    abs_of_pos ((by norm_num : (0:ℝ) < 1/8).trans_le (whole_box h hv).1)]
  exact (mul_le_of_le_one_left (by linarith [(whole_box h hv).1]) bump.le_one).trans (whole_box h hv).2

structure GoodSign (R : ℝ) : Prop where
  lower : 1/64 ≤ totalSign R
  upper : totalSign R ≤ 5

lemma totalSign_price : ∃ N : ℝ, ∀ R, N ≤ R → GoodSign R := by
  obtain ⟨N,hN⟩ := edgeAvg_price
  refine ⟨max 2 N,fun R h => ?_⟩
  obtain ⟨hl,ht⟩ := max_le_iff.mp h
  obtain ⟨ha,hb⟩ := abs_le.mp (hN R ht)
  obtain ⟨hc,hd⟩ := whole_net hl
  exact ⟨by linarith,by linarith⟩
end Twist
end
end PartTotalSign

section PartKernelReal
noncomputable section
namespace Twist
open Osc MeasureTheory Set Real
variable {L R q t u v : ℝ} {b : Base}

lemma sky_ct (a d w : ℝ) : Continuous (sky a d w) := by
  have h := cut_ct
  unfold sky cis;fun_prop

lemma sample_real {f : ℝ → ℂ} (h : Continuous f) :
    (sample f).re = ∫ v in Icc (1:ℝ) 2, bump v * (f v).re := by
  have ht : (sample f).re = ∫ v, (feel v*f v).re := (integral_re (sample_int h)).symm
  rw [ht,← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Icc (1:ℝ) 2) (fun x hx => by
      have he : feel x = 0 := by simpa using feel_off x hx (h := 0) le_rfl (by norm_num)
      rw [he,zero_mul,Complex.zero_re])]
  simp [feel,Complex.mul_re]

lemma sky_plain (w t : ℝ) : sky 0 0 w t = cis (w*t) := by
  simp [sky,show cut 0=1 by norm_num [cut]]
lemma re_cis (w : ℝ) : (cis w).re = cos w := by
  simp [cis,Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos]
lemma sky_conj (a t : ℝ) : sky a (-a) 0 t = ((cut (a*t)^2:ℝ):ℂ) := by
  have he : cut (-a*t) = cut (a*t) := by simp [cut]
  rw [sky,he];simp [cis_zero,sq]

def splitSq (z y : ℂ) := ((z.re-y.re)/2)^2-z.im^2
lemma split_symm (z y : ℂ) (he : y.im = -z.im) : splitSq y z = splitSq z y := by
  unfold splitSq
  rw [he,neg_sq,← neg_sub z.re y.re,neg_div,neg_sq]
end Twist
end
end PartKernelReal

section PartSignKernel
noncomputable section
namespace Twist
open Osc MeasureTheory Set Real
variable {L R q t u v : ℝ} {b : Base}

structure Matched (z y : ℂ) : Prop where
  vertical : y.im = -z.im
  edge : z.im = 0 ∨ z.re = y.re
variable {z y : ℂ}

lemma Matched.swap (h : Matched z y) : Matched y z :=
  ⟨by rw [h.vertical,neg_neg],h.edge.imp (fun he => by rw [h.vertical,he,neg_zero]) Eq.symm⟩

lemma Matched.integrand (h : Matched z y) (L v : ℝ) :
    (sky (L*z.im) (L*y.im) (L*(z.re-y.re)) v).re = lawSign v (L^2*splitSq z y) := by
  rw [h.vertical,mul_neg]
  rcases h.edge with he | he
  · rw [he,mul_zero,neg_zero,sky_plain,re_cis,splitSq,he,zero_pow (by decide : 2 ≠ 0),sub_zero,
      ← mul_pow,lawSign_pos (sq_nonneg _),sqrt_sq_eq_abs]
    generalize z.re-y.re = t
    rcases le_total 0 (L*(t/2)) with hs|hs
    · rw [abs_of_nonneg hs];congr 1;ring
    rw [abs_of_nonpos hs,mul_neg,cos_neg];congr 1;ring
  rw [he,sub_self,mul_zero,sky_conj,Complex.ofReal_re,splitSq,he,sub_self,zero_div,
    zero_pow (by decide : 2 ≠ 0),zero_sub,mul_neg,← mul_pow,lawSign_neg (neg_nonpos.mpr (sq_nonneg _)),
    neg_neg,sqrt_sq_eq_abs]
  rw [mul_comm v]
  rcases le_total 0 (L*z.im) with hs|hs
  · rw [abs_of_nonneg hs]
  rw [abs_of_nonpos hs];simp [cut]

lemma Matched.kernel_re (h : Matched z y) (L : ℝ) :
    (kernel L z y).re = signAt (L^2*splitSq z y) := by
  rw [kernel,sample_real (sky_ct ..),signAt]
  simp_rw [h.integrand]
end Twist
end
end PartSignKernel

section PartRuler
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)

structure Ruler (b : Base) where
  q : ℝ
  L : ℝ
  M : ℝ
  m : ℝ
  d : ℝ
  s : ℝ
  step : q = b.w (-59000)
  bound : M = b.w 200
  floor : m = b.w (-20000)
  radius : d = b.w (-39000)
  pulse : Pulse b L
  weather : Weather b
  blur : Blur b s
  decay : Decay b
  good : GoodSign (L*q)

namespace Ruler
variable {b : Base} (R : Ruler b)
include R
lemma rich : Rich b := R.weather.rich
lemma qp : 0 < R.q := (b.p _).trans_eq R.step.symm
lemma mp : 0 < R.m := (b.p _).trans_eq R.floor.symm
lemma Mp : 0 < R.M := (b.p _).trans_eq R.bound.symm
lemma dp : 0 < R.d := (b.p _).trans_eq R.radius.symm
lemma Lp : 0 < R.L := R.pulse.pos
lemma rate : R.L = b.w 60000 := R.pulse.rate
lemma prod : R.L*R.q = b.w 1000 := by
  rw [R.rate,R.step,b.prod];norm_num
lemma q1 : R.q ≤ 1 := R.step.trans_le (b.small (by decide))
lemma d1 : R.d ≤ 1 := R.radius.trans_le (b.small (by decide))
lemma m1 : R.m ≤ 1 := R.floor.trans_le (b.small (by decide))
lemma M1 : 1 ≤ R.M := (b.ge (by decide)).trans_eq R.bound.symm
lemma qd : R.q ≤ R.d := by rw [R.step,R.radius];exact b.le (by decide)
lemma qm : R.q ≤ R.m := by rw [R.step,R.floor];exact b.le (by decide)
lemma q_big : b.w 1 * R.q ≤ 1 := by rw [R.step,b.prod];exact b.small (by decide)
lemma qq : R.q^2 = b.w (-118000) := by rw [R.step,b.pow];norm_num
lemma LL : R.L^2 = b.w 120000 := by rw [R.rate,b.pow];norm_num
end Ruler
end Twist
end
end PartRuler
