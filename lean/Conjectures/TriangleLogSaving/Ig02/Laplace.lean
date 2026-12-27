import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
A one-sided exponential transform of the signed counting remainder. The
continuous series is inverted one layer at a time and is absolutely
dominated on any fixed line of inversion. The differential relation below
uses multiplication throughout so that it survives at a zero of the model.
The logarithmic derivative argument is inspired by the verified BH03.Order
proof for two regularized Dirichlet series, specialized to an ordinary point
of a first order equation.
-/

noncomputable section
namespace IGTwo
open MeasureTheory Set Filter Complex
open scoped Topology

def kernel (s : ℂ) (t : ℝ) := Complex.exp (-s * (t:ℂ))
def LT (f : ℝ → ℂ) (s : ℂ) := ∫ t, f t * kernel s t
def right (a : ℝ) := {s : ℂ | a < s.re}

lemma kr_norm (s : ℂ) (t : ℝ) :
    ‖kernel s t‖ = Real.exp (-s.re * t) := by simp [kernel, Complex.norm_exp]

lemma kr_cont (s : ℂ) : Continuous (kernel s) := by unfold kernel; fun_prop

lemma op_right (a : ℝ) : IsOpen (right a) :=
  isOpen_lt continuous_const Complex.continuous_re

lemma lap_int {f : ℝ → ℂ} {a B : ℝ} (hf : Measurable f) (hz : ∀ t ≤ 0, f t = 0)
    (hb : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ B * Real.exp (a*t))
    {s : ℂ} (hs : a < s.re) : Integrable fun t => f t * kernel s t := by
  have hi : IntegrableOn (fun t => f t * kernel s t) (Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (show a - s.re < 0 by linarith) 0).const_mul B).mono'
      (hf.mul (kr_cont s).measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, kr_norm]
    refine (mul_le_mul_of_nonneg_right (hb t ht) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have h := (integrable_indicator_iff measurableSet_Ioi).mpr hi
  refine h.congr (Eventually.of_forall fun t => ?_)
  by_cases ht : 0 < t
  · exact indicator_of_mem ht _
  · rw [indicator_of_notMem ht]; simp [hz t (le_of_not_gt ht)]

lemma lap_an {f : ℝ → ℂ} {a B : ℝ} (hf : Measurable f) (hz : ∀ t ≤ 0, f t = 0)
    (hb : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ B * Real.exp (a*t)) :
    AnalyticOnNhd ℂ (LT f) (right a) := by
  apply DifferentiableOn.analyticOnNhd _ (op_right _)
  intro s hs
  change a < s.re at hs
  obtain ⟨b, hab, hbs⟩ := exists_between hs
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  let g : ℝ → ℂ := fun t => -(t : ℂ) * f t
  have hg : Measurable g := measurable_ofReal.neg.mul hf
  have hgz (t) (ht : t ≤ 0) : g t = 0 := by simp [g, hz t ht]
  have hgb (t : ℝ) (ht : 0 < t) :
      ‖g t‖ ≤ (B / (c-a)) * Real.exp (c*t) := by
    have hp := sub_pos.mpr hac
    have hB : 0 ≤ B := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb t ht)) (Real.exp_pos _)
    have h : t ≤ Real.exp ((c-a)*t) / (c-a) := by
      rw [le_div_iff₀ hp, mul_comm]
      exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    rw [show g t = -(t : ℂ) * f t from rfl, norm_mul, norm_neg, norm_real, Real.norm_of_nonneg ht.le]
    refine (mul_le_mul h (hb t ht) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [show c*t = (c-a)*t+a*t by ring, Real.exp_add]
    ring
  have hi := (lap_int hg hgz hgb (s := (b : ℂ)) hcb).norm
  let J := fun (w : ℂ) (t : ℝ) => f t * kernel w t
  let J' := fun (w : ℂ) (t : ℝ) => g t * kernel w t
  have hm (w) : AEStronglyMeasurable (J w) volume :=
    (hf.mul (kr_cont w).measurable).aestronglyMeasurable
  have hm' : AEStronglyMeasurable (J' s) volume :=
    (hg.mul (kr_cont s).measurable).aestronglyMeasurable
  have hn := (op_right b).mem_nhds (show s ∈ right b from hbs)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := J) (F' := J') hn (Eventually.of_forall hm) (lap_int hf hz hb hs) hm'
    (by
      filter_upwards with t w hw
      change b < w.re at hw
      change ‖g t * kernel w t‖ ≤ ‖g t * kernel (b:ℂ) t‖
      by_cases ht : t ≤ 0
      · simp [hgz t ht]
      rw [norm_mul (g t) _,norm_mul (g t) _,kr_norm,kr_norm,ofReal_re]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hw.le) (le_of_not_ge ht))) (norm_nonneg _))
    hi (by
      filter_upwards with t w _
      have he := ((((hasDerivAt_id' w).neg).mul_const (t:ℂ)).cexp).const_mul (f t)
      exact he.congr_deriv (by dsimp [J',g,kernel];ring))
  exact hd.2.differentiableAt.differentiableWithinAt

def acc (f : ℝ → ℂ) (t : ℝ) : ℂ := ∫ u in Iic t, f u

lemma acc_meas {f : ℝ → ℂ} (hf : Measurable f) : Measurable (acc f) := by
  have h : StronglyMeasurable (fun p : ℝ × ℝ =>
      (Iic p.1).indicator f p.2) := by
    exact ((hf.comp measurable_snd).indicator
      (measurableSet_le measurable_snd measurable_fst)).stronglyMeasurable
  have r := h.integral_prod_right' (ν := volume)
  simp only [integral_indicator measurableSet_Iic] at r
  exact r.measurable

lemma acc_zero {f : ℝ → ℂ} (hz : ∀ t ≤ 0, f t = 0) (t : ℝ) (ht : t ≤ 0) : acc f t = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun u hu => hz u (le_trans hu ht)

lemma tail_point {K : Type} [MulZeroClass K] (u : ℝ) (v : K) (g : ℝ → K) (t : ℝ) :
    (Ici u).indicator (fun _ => v) t * g t = (Ici u).indicator (fun x => v * g x) t := by
  by_cases ht : u ≤ t <;> simp [indicator, ht]

lemma tail_int {s : ℂ} (hs : 0 < s.re) (u : ℝ) (v : ℂ) :
    Integrable fun t => (Ici u).indicator (fun _ => v) t * kernel s t := by
  simp_rw [tail_point u v (kernel s)]
  apply (integrable_indicator_iff measurableSet_Ici).mpr
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_exp_mul_complex_Ioi (show (-s).re < 0 by simpa using hs) u).const_mul v

lemma tail_eq {s : ℂ} (hs : 0 < s.re) (u : ℝ) (v : ℂ) :
    (∫ t, (Ici u).indicator (fun _ => v) t * kernel s t) = v * kernel s u / s := by
  simp_rw [tail_point u v (kernel s)]
  rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,integral_const_mul]
  unfold kernel
  rw [integral_exp_mul_complex_Ioi (by simpa using hs : (-s).re < 0),neg_div_neg_eq,mul_div_assoc]

lemma tail_norm {s : ℂ} (hs : 0 < s.re) (u : ℝ) (v : ℂ) :
    (∫ t, ‖(Ici u).indicator (fun _ => v) t * kernel s t‖) =
      ‖v * kernel s u‖ / s.re := by
  simp_rw [norm_mul, kr_norm,norm_indicator_eq_indicator_norm,tail_point u ‖v‖ (fun t => Real.exp (-s.re * t))]
  rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi]
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hs),neg_div_neg_eq,mul_div_assoc]

lemma acc_lt {f : ℝ → ℂ} (hf : Measurable f) {s : ℂ}
    (hs : 0 < s.re) (hi : Integrable fun t => f t * kernel s t) :
    LT (acc f) s = LT f s / s ∧
    Integrable (fun t => acc f t * kernel s t) := by
  let J := fun (u t : ℝ) => (Ici u).indicator (fun _ => f u) t * kernel s t
  have hm : AEStronglyMeasurable (Function.uncurry J) (volume.prod volume) :=
    (((hf.comp measurable_fst).indicator (measurableSet_le measurable_fst measurable_snd)).mul
       ((kr_cont s).measurable.comp measurable_snd)).aestronglyMeasurable
  have hJ : Integrable (Function.uncurry J) (volume.prod volume) := by
    rw [integrable_prod_iff hm]
    refine ⟨Eventually.of_forall fun u => tail_int hs u (f u), ?_⟩
    simp only [Function.uncurry, J, tail_norm hs]
    exact hi.norm.div_const _
  have h := integral_integral_swap (f := J) hJ
  have he (u t : ℝ) : J u t = (Iic t).indicator f u * kernel s t := by
    simp only [J, indicator, mem_Iic,mem_Ici]
  have h1 (u : ℝ) : (∫ t, J u t) = f u * kernel s u / s := tail_eq hs _ _
  simp_rw [h1, he, integral_mul_const, integral_indicator measurableSet_Iic] at h
  rw [integral_div] at h
  refine ⟨h.symm, ?_⟩
  have hiJ : Integrable (fun t => ∫ u, J u t) := hJ.integral_prod_right
  simp_rw [he,integral_mul_const,integral_indicator measurableSet_Iic] at hiJ
  exact hiJ

structure SeriesBound (a : ℝ) (m : ℕ → ℝ → ℂ) where
  b : ℕ → ℝ
  summ : Summable b
  nn : ∀ j, 0 ≤ b j
  cont : ∀ j, Continuous (m j)
  zero : ∀ j t, t ≤ 0 → m j t = 0
  bound : ∀ j t, ‖m j t‖ ≤ b j * Real.exp (a*t)

def series (m : ℕ → ℝ → ℂ) (t : ℝ) : ℂ := ∑' j, m j t

namespace SeriesBound

variable {m : ℕ → ℝ → ℂ} {a : ℝ} (h : SeriesBound a m)

def total (h : SeriesBound a m) := ∑' j, h.b j
lemma total_nn : 0 ≤ h.total := tsum_nonneg h.nn

include h in
lemma meas : Measurable (series m) :=
  Measurable.tsum fun j => (h.cont j).measurable

include h in
lemma van (t) (ht : t ≤ 0) : series m t = 0 := by
  simp [series,fun j => h.zero j t ht]

include h in
lemma sm (t : ℝ) : Summable (fun j => ‖m j t‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => h.bound j t)
    (h.summ.mul_right _)

lemma norm_series (t : ℝ) : ‖series m t‖ ≤ h.total * Real.exp (a*t) := by
  unfold total
  rw [← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm (h.sm t)).trans
    ((h.sm t).tsum_le_tsum (fun j => h.bound j t) (h.summ.mul_right _))

include h in
lemma acc_sum (ha : 0 < a) (t : ℝ) :
    HasSum (fun j => acc (m j) t) (acc (series m) t) := by
  have he := integrableOn_exp_mul_Iic ha t
  refine hasSum_integral_of_summable_integral_norm (F := m) (μ := volume.restrict (Iic t))
    (fun j => (he.const_mul (h.b j)).mono' (h.cont j).aestronglyMeasurable
      (Eventually.of_forall (h.bound j))) ?_
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    ?_ (h.summ.mul_right (∫ u in Iic t, Real.exp (a*u)))
  intro j
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (he.const_mul _) (Eventually.of_forall (h.bound j))

include h in
lemma lt_sum {s : ℂ} (hs : a < s.re) :
    HasSum (fun j => LT (m j) s) (LT (series m) s) := by
  let f := fun j t => m j t * kernel s t
  have hi (j) : Integrable (f j) :=
    lap_int (h.cont j).measurable (h.zero j) (fun t _ => h.bound j t) hs
  have he := integrableOn_exp_mul_Ioi (show a - s.re < 0 by linarith) 0
  have hu : Summable (fun j => ∫ t, ‖f j t‖) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      ?_ (h.summ.mul_right (∫ t in Ioi 0, Real.exp ((a-s.re)*t)))
    intro j
    rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      ((integrable_indicator_iff measurableSet_Ioi).mpr (he.const_mul _)) ?_
    filter_upwards with t
    by_cases ht : 0 < t
    · rw [indicator_of_mem ht]
      dsimp [f]
      rw [norm_mul,kr_norm]
      refine (mul_le_mul_of_nonneg_right (h.bound j t) (Real.exp_pos _).le).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    · simp [f, h.zero j t (le_of_not_gt ht),indicator,ht]
  have hsum := hasSum_integral_of_summable_integral_norm hi hu
  simp only [f,tsum_mul_right] at hsum
  exact hsum
end SeriesBound

def jumps (f : ℕ → ℂ) (t : ℝ) := ∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, f n

def pulse (f : ℕ → ℂ) (n : ℕ) (t : ℝ) :=
  (Ici (Real.log n)).indicator (fun _ => f n) t

lemma jumps_eq {f : ℕ → ℂ} (h0 : f 0 = 0) (t : ℝ) :
    jumps f t = ∑' n, pulse f n t := by
  have iff (n : ℕ) (hn : n ≠ 0) :
      n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊ ↔ Real.log n ≤ t := by
    rw [Finset.mem_Icc, and_iff_right (Nat.one_le_iff_ne_zero.mpr hn),
      Nat.le_floor_iff (Real.exp_pos _).le,Real.log_le_iff_le_exp (by positivity : 0 < (n:ℝ))]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊Real.exp t⌋₊)]
  · apply Finset.sum_congr rfl
    intro n hn
    exact (indicator_of_mem (s := Ici (Real.log n)) (a := t) ((iff n (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)).mp hn) (fun _ => f n)).symm
  · intro n hn
    by_cases h : n = 0
    · simp [pulse,h,h0]
    exact indicator_of_notMem (mt (iff n h).mpr hn) _

lemma jumps_meas {f : ℕ → ℂ} (h0 : f 0 = 0) : Measurable (jumps f) := by
  rw [funext (jumps_eq h0)]
  exact Measurable.tsum fun _ => measurable_const.indicator measurableSet_Ici

lemma jumps_van {f : ℕ → ℂ} (h1 : f 1 = 0) (t : ℝ) (ht : t ≤ 0) : jumps f t = 0 := by
  apply Finset.sum_eq_zero
  have hl : ⌊Real.exp t⌋₊ ≤ 1 := Nat.floor_le_of_le (by simpa using Real.exp_le_exp.mpr ht)
  intro n hn
  obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hn
  rwa [show n = 1 by omega]

lemma term {f : ℕ → ℂ} (h0 : f 0 = 0) (s : ℂ) (n : ℕ) :
    f n * kernel s (Real.log n) = LSeries.term f s n := by
  by_cases hn : n = 0
  · simp [hn,h0]
  rw [LSeries.term_of_ne_zero hn,kernel,Complex.ofReal_log (Nat.cast_nonneg n),
    ofReal_natCast,Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),neg_mul,
    mul_comm s,Complex.exp_neg,div_eq_mul_inv]

lemma jumps_lt {f : ℕ → ℂ} (h0 : f 0 = 0) {s : ℂ} (hs : 0 < s.re)
    (h : LSeriesSummable f s) : LT (jumps f) s = LSeries f s / s := by
  let g := fun n t => pulse f n t * kernel s t
  have hi (n) : Integrable (g n) := tail_int hs _ _
  have hn : Summable (fun n => ∫ t, ‖g n t‖) := by
    simp only [g,pulse,tail_norm hs,term h0]
    exact (show Summable (LSeries.term f s) from h).norm.div_const _
  have he := integral_tsum_of_summable_integral_norm hi hn
  simp only [g,tsum_mul_right,← jumps_eq h0] at he
  rw [LT,← he]
  simp only [pulse,tail_eq hs, term h0,tsum_div_const,LSeries]
namespace SeriesBound
variable {m : ℕ → ℝ → ℂ} {a : ℝ} (h : SeriesBound a m)

include h in
lemma acc_int (ha : 0 < a) (t : ℝ) : IntegrableOn (series m) (Iic t) :=
  ((integrableOn_exp_mul_Iic ha t).const_mul h.total).mono' h.meas.aestronglyMeasurable
    (Eventually.of_forall h.norm_series)

lemma increment (ha : 0 < a) (ha' : a ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    ‖acc (series m) t - acc (series m) (Real.log ⌊Real.exp t⌋₊)‖ ≤ 2*h.total := by
  let n : ℝ := ⌊Real.exp t⌋₊
  have hn : 1 ≤ n :=
    Nat.one_le_cast.mpr ((Nat.le_floor_iff (Real.exp_pos t).le).mpr (by simpa using Real.one_le_exp ht))
  have hn0 : 0 < n := by linarith
  have hnt : Real.log n ≤ t :=
    (Real.log_le_iff_le_exp hn0).mpr (Nat.floor_le (Real.exp_pos t).le)
  have he : Real.exp t < n + 1 := Nat.lt_floor_add_one _
  have he' : Real.exp (a*t) ≤ 2*n := by
    refine (Real.exp_le_exp.mpr (show a*t ≤ t by nlinarith)).trans ?_
    linarith
  have ht' : t - Real.log n ≤ 1/n := by
    have h₁ := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos t) hn0)
    rw [Real.log_div (Real.exp_pos t).ne' hn0.ne',Real.log_exp] at h₁
    refine h₁.trans ?_
    field_simp;linarith
  have hcoord : Iic t \ Iic (Real.log n) = Ioc (Real.log n) t := by
    ext u
    simp [and_comm]
  change ‖acc (series m) t - acc (series m) (Real.log n)‖ ≤ _
  unfold acc
  rw [← setIntegral_sdiff measurableSet_Iic (h.acc_int ha t) (Iic_subset_Iic.mpr hnt), hcoord]
  have hb (u : ℝ) (hu : u ∈ Ioc (Real.log n) t) :
      ‖series m u‖ ≤ h.total * Real.exp (a*t) :=
    (h.norm_series u).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hu.2 ha.le)) h.total_nn)
  refine (norm_setIntegral_le_of_norm_le_const (by simp [Real.volume_Ioc]) hb).trans ?_
  rw [Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hnt)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left he' h.total_nn) ht'
    (sub_nonneg.mpr hnt) (mul_nonneg h.total_nn (by positivity))).trans_eq
    (by field_simp)
end SeriesBound

def residueFn (f : ℕ → ℂ) (m : ℕ → ℝ → ℂ) : ℝ → ℂ :=
  fun t => jumps f t - acc (series m) t

def correction (f : ℕ → ℂ) (m : ℕ → ℝ → ℂ) (s : ℂ) := s * LT (residueFn f m) s

lemma correction_an {f : ℕ → ℂ} {m : ℕ → ℝ → ℂ} {a B : ℝ}
    (h0 : f 0 = 0) (h1 : f 1 = 0) (h : SeriesBound a m) (ha : 0 < a) (hb : a ≤ 1)
    (hp : 0 ≤ B)
    (hN : ∀ n : ℕ, 1 ≤ n →
      ‖(∑ i ∈ Finset.Icc 1 n, f i) - acc (series m) (Real.log n)‖ ≤ B * (n:ℝ) ^ (0.45:ℝ)) :
    AnalyticOnNhd ℂ (correction f m) (right (1/2)) ∧
    ∀ s : ℂ, 1 < s.re → LSeriesSummable f s →
      correction f m s = LSeries f s - LT (series m) s := by
  have hm : Measurable (residueFn f m) := (jumps_meas h0).sub (acc_meas h.meas)
  have hz (t) (ht : t ≤ 0) : residueFn f m t = 0 := by
    rw [residueFn, jumps_van h1 t ht, acc_zero h.van t ht, sub_zero]
  have hi (t : ℝ) (ht : 0 < t) :
      ‖residueFn f m t‖ ≤ (B+2*h.total) * Real.exp (1/2*t) := by
    let n := ⌊Real.exp t⌋₊
    have hn : 1 ≤ n := (Nat.le_floor_iff (Real.exp_pos t).le).mpr
      (by simpa using Real.one_le_exp ht.le)
    have hx : (n:ℝ) ^ (0.45:ℝ) ≤ Real.exp (1/2*t) := by
      rw [Real.rpow_def_of_pos (show (0:ℝ) < n by exact_mod_cast hn),Real.exp_le_exp]
      have hl : Real.log n ≤ t := (Real.log_le_iff_le_exp (by positivity : 0 < (n:ℝ))).mpr
        (Nat.floor_le (Real.exp_pos t).le)
      linarith
    rw [add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub (jumps f t) (acc (series m) (Real.log n))
      (acc (series m) t)).trans (add_le_add
        ((hN n hn).trans (mul_le_mul_of_nonneg_left hx hp))
        (by
          rw [norm_sub_rev]
          exact (h.increment ha hb t ht.le).trans (le_mul_of_one_le_right
            (mul_nonneg (by norm_num) h.total_nn) (Real.one_le_exp (by linarith)))))
  refine ⟨analyticOnNhd_id.mul (lap_an hm hz hi), ?_⟩
  intro s hs hls
  have hs0 : 0 < s.re := by linarith
  have hn : s ≠ 0 := by intro he; rw [he,zero_re] at hs0; exact lt_irrefl _ hs0
  obtain ⟨he,hi'⟩ := acc_lt h.meas hs0 (lap_int h.meas h.van (fun t _ => h.norm_series t) (hb.trans_lt hs))
  have hr := lap_int hm hz hi (show 1/2 < s.re by linarith)
  have hj : LT (jumps f) s = LT (residueFn f m) s + LT (acc (series m)) s := by
    unfold LT
    rw [← integral_add hr hi']
    congr 1
    ext t : 1
    simp only [residueFn, ← add_mul, sub_add_cancel]
  rw [he, jumps_lt h0 hs0 hls] at hj
  rw [correction,show LT (residueFn f m) s = _ from eq_sub_of_add_eq hj.symm]
  field_simp
end IGTwo
noncomputable section
namespace IGTwo
open Filter Set Complex
open scoped Topology

lemma right_conn (a : ℝ) : IsPreconnected (right a) := by
  have h : Convex ℝ (right a) := by
    intro x hx y hy u v hu hv hvu
    change a < x.re at hx
    change a < y.re at hy
    change a < (u • x + v • y).re
    simp only [add_re, smul_re, smul_eq_mul]
    rcases hu.eq_or_lt with hu | hu
    · subst u; simp_all
    nlinarith [mul_lt_mul_of_pos_left hx hu, mul_le_mul_of_nonneg_left hy.le hv,
      congrArg (· * a) hvu]
  exact h.isPreconnected

lemma ordinary_nonzero {F d b : ℂ → ℂ} {s : ℂ}
    (hf : AnalyticAt ℂ F s) (hord : analyticOrderAt F s ≠ ⊤)
    (hd : AnalyticAt ℂ d s) (hb : AnalyticAt ℂ b s) (hn : d s ≠ 0)
    (he : ∀ᶠ w in 𝓝 s, deriv F w * d w = F w * b w) : F s ≠ 0 := by
  have hF : ∀ᶠ w in 𝓝[≠] s, F w ≠ 0 :=
    hf.eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun h => hord (analyticOrderAt_eq_top.mpr h))
  have hg : logDeriv F =ᶠ[𝓝[≠] s] b / d := by
    filter_upwards [hF, he.filter_mono nhdsWithin_le_nhds,
      (hd.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds] with w hw hwd hd'
    rw [logDeriv_apply, Pi.div_apply, div_eq_div_iff hw hd', hwd, mul_comm]
  have hge : 0 ≤ meromorphicOrderAt (logDeriv F) s := by
    rw [meromorphicOrderAt_congr hg]
    exact (hb.div hd hn).meromorphicOrderAt_nonneg
  by_contra h
  have h1 : meromorphicOrderAt F s ≠ 0 := by
    rw [hf.meromorphicOrderAt_eq,← Nat.cast_analyticOrderNatAt hord, ENat.map_natCast]
    intro he
    have h0 : analyticOrderNatAt F s = 0 := by exact_mod_cast he
    exact (hf.analyticOrderAt_eq_zero.mp
      (by rw [← Nat.cast_analyticOrderNatAt hord,h0,Nat.cast_zero])) h
  have h2 : meromorphicOrderAt F s ≠ ⊤ := by
    rw [hf.meromorphicOrderAt_eq,← Nat.cast_analyticOrderNatAt hord, ENat.map_natCast]
    exact WithTop.coe_ne_top
  rw [meromorphicOrderAt_logDeriv_eq_neg_one h1 h2] at hge
  exact (not_le.mpr (WithTop.coe_lt_coe.mpr (neg_one_lt_zero : (-1:ℤ) < 0))) hge

def eqD (Z M : ℂ → ℂ) := fun w => Z w * (1 + M w)
def eqB (Z M E : ℂ → ℂ) := fun w =>
  deriv Z w * (1 + M w) + Z w * (deriv M w - E w * (1 + M w))

structure Relation (F Z M E : ℂ → ℂ) : Prop where
  af : AnalyticOnNhd ℂ F (right (1/2))
  az : AnalyticOnNhd ℂ Z (right (1/2))
  am : AnalyticOnNhd ℂ M (right (1/2))
  ae : AnalyticOnNhd ℂ E (right (1/2))
  f1 : F 1 = 1
  law : ∀ s ∈ right (1/2), deriv F s * eqD Z M s = F s * eqB Z M E s

lemma relation {F Z M E : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ F (right (1/2))) (hz : AnalyticOnNhd ℂ Z (right (1/2)))
    (hm : AnalyticOnNhd ℂ M (right (1/2))) (he : AnalyticOnNhd ℂ E (right (1/2)))
    (hf1 : F 1 = 1) {u : ℂ} (hu : u ∈ right (1/2))
    (hh : ∀ᶠ w in 𝓝 u, ∃ D : ℂ, F w * Z w * D = F w * deriv Z w - deriv F w * Z w ∧
      D * (1+M w) = E w * (1+M w) - deriv M w) :
    Relation F Z M E := by
  refine ⟨hf,hz,hm,he,hf1,?_⟩
  have h1 : AnalyticOnNhd ℂ (fun w => deriv F w * eqD Z M w) (right (1/2)) :=
    hf.deriv.mul (hz.mul (analyticOnNhd_const.add hm))
  have h2 : AnalyticOnNhd ℂ (fun w => F w * eqB Z M E w) (right (1/2)) :=
    hf.mul ((hz.deriv.mul (analyticOnNhd_const.add hm)).add
      (hz.mul (hm.deriv.sub (he.mul (analyticOnNhd_const.add hm)))))
  apply h1.eqOn_of_preconnected_of_eventuallyEq h2 (right_conn _) hu
  filter_upwards [hh] with w hw
  obtain ⟨D,hD,hde⟩ := hw
  dsimp [eqD,eqB]
  linear_combination (1+M w)*hD - (F w*Z w)*hde

namespace Relation
variable {F Z M E : ℂ → ℂ} (h : Relation F Z M E)

include h in
lemma nz {x : ℝ} (hx : 1/2 < x) (hz : Z x ≠ 0) (hm : 1 + M x ≠ 0) :
    F x ≠ 0 := by
  have hs : (x:ℂ) ∈ right (1/2) := hx
  have h1 : (1:ℂ) ∈ right (1/2) := by simp [right]; norm_num
  have htop := h.af.analyticOrderAt_ne_top_of_isPreconnected (right_conn _) h1 hs
    ((h.af 1 h1).analyticOrderAt_eq_zero.mpr (by rw [h.f1];exact one_ne_zero) ▸ ENat.zero_ne_top)
  have hD : AnalyticAt ℂ (eqD Z M) x := (h.az _ hs).mul (analyticAt_const.add (h.am _ hs))
  have hB : AnalyticAt ℂ (eqB Z M E) x :=
    ((h.az _ hs).deriv.mul (analyticAt_const.add (h.am _ hs))).add
      ((h.az _ hs).mul ((h.am _ hs).deriv.sub
        ((h.ae _ hs).mul (analyticAt_const.add (h.am _ hs)))))
  apply ordinary_nonzero (h.af _ hs) htop hD hB (mul_ne_zero hz hm)
  filter_upwards [(op_right _).mem_nhds hs] with w hw using h.law w hw

include h in
lemma pos (hz : ∀ x : ℝ, 1/2 < x → x ≤ 1 → Z x ≠ 0)
    (hm : ∀ x : ℝ, 1 + M x ≠ 0)
    (hf : ∀ x : ℝ, (F x).im = 0)
    (β : ℝ) (hb : 1/2 < β) (hb1 : β < 1) : 0 < (F β).re := by
  let f := fun x : ℝ => (F x).re
  have hc : ContinuousOn f (Icc β 1) := by
    intro x hx
    have hs : (x:ℂ) ∈ right (1/2) := hb.trans_le hx.1
    exact (continuous_re.continuousAt.comp
      ((h.af x hs).continuousAt.comp continuous_ofReal.continuousAt)).continuousWithinAt
  by_contra! hn
  obtain ⟨x,hx,h0⟩ := intermediate_value_Icc hb1.le hc
    (show 0 ∈ Icc (f β) (f 1) from ⟨hn,by simp [f,h.f1]⟩)
  exact h.nz (hb.trans_le hx.1) (hz x (hb.trans_le hx.1) hx.2) (hm x)
    (Complex.ext (by exact h0) (by rw [hf,zero_im]))

include h in
lemma root {z : ℂ} (hz : 1/2 < z.re) (hM : 1 + M z = 0) (hd : deriv M z ≠ 0)
    (hZ : Z z = 0 → F z = 0) : F z = 0 := by
  by_cases hzz : Z z = 0
  · exact hZ hzz
  have he := h.law z hz
  simp only [eqD,eqB,hM,mul_zero,sub_zero,zero_add] at he
  exact (mul_eq_zero.mp he.symm).resolve_right (mul_ne_zero hzz hd)
end Relation
end IGTwo

namespace IGTwo
open Complex Filter
open scoped Topology

lemma extract {F Z M : ℂ → ℂ} {f : ℕ → ℂ} {m : ℕ → ℝ → ℂ}
    {a B : ℝ}
    (h0 : f 0 = 0) (h1 : f 1 = 0) (h : SeriesBound a m) (ha : 0 < a) (hb : a ≤ 1)
    (hp : 0 ≤ B)
    (hN : ∀ n : ℕ, 1 ≤ n →
      ‖(∑ i ∈ Finset.Icc 1 n, f i) - acc (series m) (Real.log n)‖ ≤ B * (n:ℝ) ^ (0.45:ℝ))
    (hf : AnalyticOnNhd ℂ F (right (1/2))) (hz : AnalyticOnNhd ℂ Z (right (1/2)))
    (hm : AnalyticOnNhd ℂ M (right (1/2))) (hf1 : F 1 = 1)
    (hfar : ∀ s : ℂ, 1 < s.re → LSeriesSummable f s ∧
      F s * Z s * LSeries f s = F s * deriv Z s - deriv F s * Z s)
    (hs : ∃ s : ℂ, 1 < s.re ∧ ‖M s‖ < 1)
    (hmom : ∀ (j : ℕ) (s : ℂ), LT (m j) s = -deriv M s * (-M s)^j) :
    Relation F Z M (correction f m) := by
  obtain ⟨he, heq⟩ := correction_an h0 h1 h ha hb hp hN
  obtain ⟨u, hu, hmu⟩ := hs
  have hu' : u ∈ right (1/2) := by change 1/2 < u.re;linarith
  apply relation hf hz hm he hf1 hu'
  have hn := ((hm u hu').continuousAt.norm.eventually (gt_mem_nhds hmu))
  filter_upwards [hn,(op_right 1).mem_nhds (show u ∈ right 1 from hu)] with w hmw hw
  change ‖M w‖ < 1 at hmw
  change 1 < w.re at hw
  obtain ⟨hw1,hw2⟩ := hfar w hw
  refine ⟨LSeries f w,hw2,?_⟩
  have hg := (hasSum_geometric_of_norm_lt_one (by rwa [norm_neg] : ‖-M w‖ < 1)).mul_left (-deriv M w)
  have hsum := h.lt_sum (hb.trans_lt hw)
  simp only [hmom] at hsum
  have hmw' : 1 + M w ≠ 0 := by
    intro hx
    have : M w = -1 := by linear_combination hx
    simp [this] at hmw
  rw [heq w hw hw1,hsum.unique hg,sub_neg_eq_add]
  field_simp
  ring

end IGTwo

namespace IGTwo
open MeasureTheory Complex Filter

/-- Bound a family of inverse transforms with a single integrable majorant. -/
lemma majorant {m : ℕ → ℝ → ℂ} {a q : ℝ} {r : ℂ} {J : ℝ → ℝ}
    {V : ℝ → ℂ} {T : ℕ → ℝ → ℂ}
    (hc : ∀ j, Continuous (m j)) (hz : ∀ j t, t ≤ 0 → m j t = 0)
    (hq : 0 ≤ q) (h1 : q < 1)
    (hi : Integrable J) (hv : ∀ t, (V t).re = a)
    (hs : ∀ j t, ‖T j t‖ ≤ J t * q^j)
    (h : ∀ j y, m j y = r * ∫ t, T j t * Complex.exp (V t * y)) :
    Nonempty (SeriesBound a m) := by
  let C := ‖r‖ * (∫ t, J t)
  have hj (t : ℝ) : 0 ≤ J t := by simpa using (norm_nonneg _).trans (hs 0 t)
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) (integral_nonneg hj)
  refine ⟨⟨fun j => C * q^j, (summable_geometric_of_lt_one hq h1).mul_left _,
    fun _ => by positivity, hc, hz, ?_⟩⟩
  intro j t
  have hb (u : ℝ) : ‖T j u * Complex.exp (V u * t)‖ ≤ J u * q^j * Real.exp (a*t) := by
    rw [norm_mul, norm_exp, mul_re, hv, ofReal_re, ofReal_im, mul_zero,sub_zero]
    exact mul_le_mul_of_nonneg_right (hs j u) (Real.exp_pos _).le
  rw [h,norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      ((hi.mul_const _).mul_const _) (Eventually.of_forall hb)) (norm_nonneg _)).trans_eq ?_
  rw [integral_mul_const,integral_mul_const]
  unfold C
  ring

lemma real_axis {A : ℝ → ℝ} (x : ℝ) :
    (↑(∫ t in Set.Ici (1:ℝ), (A t - t) * t^(-x-1) : ℝ) : ℂ) =
      ∫ t in Set.Ici (1:ℝ), ((A t - t : ℝ):ℂ)*(t:ℂ)^(-(x:ℂ)-1) := by
  rw [← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ici
  intro t ht
  simp only [Complex.ofReal_mul, Complex.ofReal_cpow (zero_le_one.trans ht),
    Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_one]

lemma small_point {M : ℂ → ℂ} {C : ℝ} (hc : 0 < C)
    (hM : ∀ s : ℂ, -1 ≤ s.re → ‖M s‖ ≤ C / (1 + ‖s‖)^2) :
    ∃ s : ℂ, 1 < s.re ∧ ‖M s‖ < 1 := by
  refine ⟨((C+2:ℝ):ℂ),by rw [ofReal_re];linarith,?_⟩
  apply (hM _ (by rw [ofReal_re];linarith)).trans_lt
  rw [norm_real,Real.norm_of_nonneg (by linarith)]
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

end IGTwo

namespace IGTwo
open MeasureTheory Complex
lemma real_seed (h : ℝ → ℝ) (hh : ∀ y, 0 ≤ h y) (T x q : ℝ) (hq : 0 ≤ q) :
    (1:ℂ) + (q:ℂ) * Complex.exp (-(x:ℂ) * T) *
      (∫ y, (h y:ℂ) * Complex.exp (-(x:ℂ) * y)) ≠ 0 := by
  have hn : 0 ≤ ∫ y, h y * Real.exp (-x*y) :=
    integral_nonneg (fun y => mul_nonneg (hh y) (Real.exp_pos _).le)
  have hp : 0 < 1 + q * Real.exp (-x*T) * ∫ y, h y * Real.exp (-x*y) :=
    zero_lt_one.trans_le (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hq (Real.exp_pos _).le) hn))
  have hc := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [ofReal_add,ofReal_one,ofReal_mul,ofReal_mul,ofReal_exp,ofReal_mul,ofReal_neg,
    ← integral_complex_ofReal] at hc
  simpa only [ofReal_mul,ofReal_exp,ofReal_neg] using hc
end IGTwo
