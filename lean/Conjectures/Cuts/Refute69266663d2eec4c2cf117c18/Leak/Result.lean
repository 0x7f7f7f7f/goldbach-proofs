import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Basic
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Kernel

open MeasureTheory
noncomputable section

namespace Annulus

namespace Leak

/- Unit pulse and its first differences, with and without the linear weight. -/

lemma pulse_one (t : ℝ) :
    pulse 1 t = (Real.sinc (t/2) : ℂ) * e (-5*t/2) := by
  rw [pulse, Real.sqrt_one, one_mul, one_mul, mul_one]
  rw [show -(0 + 5 / 2) * t = -5*t/2 by ring]
  rfl

lemma pulse_cont : Continuous (pulse 1) := by
  simp_rw [funext pulse_one]
  have := e_cont
  fun_prop

lemma pulse_le (t : ℝ) : ‖pulse 1 t‖ ≤ 1 := by
  rw [pulse_one, norm_mul, e_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_sinc_le_one _

lemma weighted_pulse (t : ℝ) :
    (t : ℂ) * pulse 1 t = Complex.I * (e (-t*3) - e (-t*2)) := by
  have hs : t * Real.sinc (t/2) = 2 * Real.sin (t/2) := by
    by_cases ht : t = 0
    · simp [ht]
    rw [Real.sinc_of_ne_zero (by exact div_ne_zero ht (by norm_num))]
    field_simp
  have he (u : ℝ) : Complex.I * (e (-u) - e u) = 2 * Real.sin u := by
    simp only [e, Complex.ofReal_neg, mul_comm Complex.I (u : ℂ),
      mul_comm Complex.I (-(u : ℂ)), Complex.exp_mul_I, Complex.cos_neg,
      Complex.sin_neg, Complex.ofReal_sin]
    linear_combination -2 * Complex.sin u * Complex.I_sq
  rw [pulse_one, ← mul_assoc, ← Complex.ofReal_mul, hs, Complex.ofReal_mul,
    Complex.ofReal_ofNat, ← he, mul_assoc, sub_mul, ← e_add, ← e_add]
  ring_nf

lemma pulse_int (t : ℝ) : pulse 1 t = ∫ a in (2 : ℝ)..3, e (-t*a) := by
  by_cases ht : t = 0
  · simp [ht, pulse_one, e, intervalIntegral.integral_const, Complex.real_smul]
    norm_num
  have hne : Complex.I * (-(t : ℂ)) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ht))
  have he (a : ℝ) : e (-t*a) = Complex.exp (Complex.I * (-(t : ℂ)) * a) := by
    rw [e, Complex.ofReal_mul, Complex.ofReal_neg, mul_assoc]
  simp_rw [he]
  rw [integral_exp_mul_complex hne, ← he, ← he, eq_div_iff hne]
  calc
    _ = -Complex.I * (t * pulse 1 t) := by ring
    _ = _ := by rw [weighted_pulse, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

lemma e_lip (s t : ℝ) : ‖e s - e t‖ ≤ |s-t| := by
  rw [show e s - e t = (e (s-t) - 1) * e t by
        rw [sub_mul, one_mul, ← e_add, sub_add_cancel],
      norm_mul, e_norm, mul_one, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma pulse_lip (s t : ℝ) : ‖pulse 1 s - pulse 1 t‖ ≤ 3 * |s-t| := by
  have hc (u : ℝ) : Continuous (fun a : ℝ => e (-u*a)) :=
    e_cont.comp (by fun_prop : Continuous (fun a : ℝ => -u*a))
  rw [pulse_int, pulse_int, ← intervalIntegral.integral_sub
    ((hc s).intervalIntegrable _ _) ((hc t).intervalIntegrable _ _)]
  calc
    _ ≤ 3 * |s-t| * |(3:ℝ)-2| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro a ha
      rw [Set.uIoc_of_le (by norm_num)] at ha
      refine (e_lip _ _).trans ?_
      rw [show -s*a - -t*a = a * (-(s-t)) by ring, abs_mul, abs_neg,
        abs_of_pos (show 0 < a by linarith [ha.1])]
      exact mul_le_mul_of_nonneg_right ha.2 (abs_nonneg _)
    _ = _ := by norm_num

lemma pulse_decay (t : ℝ) : |t| * ‖pulse 1 t‖ ≤ 2 := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul, weighted_pulse,
    norm_mul, Complex.norm_I, one_mul]
  exact (norm_sub_le _ _).trans (by rw [e_norm, e_norm]; norm_num)

lemma pulse_lip_decay (s t : ℝ) :
    |s| * ‖pulse 1 s - pulse 1 t‖ ≤ 6 * |s-t| := by
  have hh (a : ℝ) : ‖e (-s*a) - e (-t*a)‖ ≤ |a| * |s-t| := by
    refine (e_lip _ _).trans ?_
    rw [show -s*a - -t*a = a * (-(s-t)) by ring, abs_mul, abs_neg]
  have hw : ‖(s : ℂ) * pulse 1 s - t * pulse 1 t‖ ≤ 5 * |s-t| := by
    rw [weighted_pulse, weighted_pulse, ← mul_sub, norm_mul, Complex.norm_I,
      one_mul, sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans ((add_le_add (hh 3) (hh 2)).trans ?_)
    norm_num
    linarith
  rw [← Real.norm_eq_abs s, ← Complex.norm_real, ← norm_mul,
    show (s : ℂ) * (pulse 1 s - pulse 1 t) =
      ((s : ℂ) * pulse 1 s - t * pulse 1 t) - ((s-t : ℝ) : ℂ) * pulse 1 t by
        rw [Complex.ofReal_sub]
        ring]
  refine (norm_sub_le _ _).trans ((add_le_add hw (le_refl _)).trans ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  nlinarith [mul_le_mul_of_nonneg_left (pulse_le t) (abs_nonneg (s-t))]

def weight (t : ℝ) : ℂ := Complex.normSq (pulse 1 t)

lemma weight_cont : Continuous weight :=
  Complex.continuous_ofReal.comp (Complex.continuous_normSq.comp pulse_cont)

lemma weight_norm (t : ℝ) : ‖weight t‖ = ‖pulse 1 t‖ ^ 2 := by
  rw [weight, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Complex.normSq_nonneg _),
    Complex.normSq_eq_norm_sq]

lemma weight_decay (t : ℝ) : (1 + t^2) * ‖weight t‖ ≤ 5 := by
  rw [weight_norm, add_mul, one_mul, ← mul_pow, ← sq_abs (t * ‖pulse 1 t‖),
    abs_mul, abs_of_nonneg (norm_nonneg _)]
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (pulse_le t) 2
  have h₂ := pow_le_pow_left₀ (by positivity) (pulse_decay t) 2
  linarith

lemma weight_int : Integrable weight := by
  refine (integrable_inv_one_add_sq.const_mul 5).mono' weight_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact weight_decay t

lemma pulse_scale (h t : ℝ) :
    pulse h t = (Real.sqrt h : ℂ) * pulse 1 (h*t) := by
  rw [pulse, pulse, one_mul, Real.sqrt_one, one_mul, mul_one, Complex.ofReal_mul]
  rw [mul_assoc, mul_assoc (-(0 + 5/2) : ℝ)]

def core (v w s : ℝ) : ℂ := weight s * pulse 1 (v-s) * star (pulse 1 (w-s))

lemma core_le (v w s : ℝ) : ‖core v w s‖ ≤ ‖weight s‖ := by
  rw [core, norm_mul, norm_mul, norm_star]
  exact (mul_le_of_le_one_right (by positivity) (pulse_le _)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (pulse_le _))

lemma core_cont (v w : ℝ) : Continuous (core v w) := by
  unfold core
  have := pulse_cont
  have hw := weight_cont
  fun_prop

lemma core_int (v w : ℝ) : Integrable (core v w) :=
  weight_int.norm.mono' (core_cont v w).aestronglyMeasurable
    (Filter.Eventually.of_forall (core_le v w))

lemma scale_core {h : ℝ} (hh : 0 < h) (v w s : ℝ) :
    (Complex.normSq (pulse h s) : ℂ) * pulse h (v-s) * star (pulse h (w-s)) =
      (h : ℂ)^2 * core (h*v) (h*w) (h*s) := by
  have hs : (Real.sqrt h : ℂ) * Real.sqrt h = (h : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hh.le
  have hr : star (Real.sqrt h : ℂ) = (Real.sqrt h : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  rw [pulse_scale h s, pulse_scale h (v-s), pulse_scale h (w-s), Complex.normSq_mul,
    Complex.normSq_ofReal, Real.mul_self_sqrt hh.le, Complex.ofReal_mul,
    star_mul, hr,
    mul_sub, mul_sub, core, weight]
  linear_combination (h : ℂ) * (Complex.normSq (pulse 1 (h*s)) : ℂ) *
    pulse 1 (h*v-h*s) * star (pulse 1 (h*w-h*s)) * hs

end Leak

open Leak

theorem bil_scale {h : ℝ} (hh : 0 < h) (v w : ℝ) :
    bil h v w = (h : ℂ) * bil 1 (h*v) (h*w) := by
  have hn : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  unfold bil
  simp_rw [scale_core hh]
  rw [integral_const_mul, Measure.integral_comp_mul_left (core (h*v) (h*w)),
    abs_of_pos (inv_pos.mpr hh), Complex.real_smul, Complex.ofReal_inv]
  change (h : ℂ)^2 * ((h : ℂ)⁻¹ * ∫ s, core (h*v) (h*w) s) / _ =
    (h : ℂ) * ((∫ s, core (h*v) (h*w) s) / _)
  rw [← mul_assoc, sq, mul_assoc (h : ℂ) (h : ℂ), mul_inv_cancel₀ hn, mul_one, mul_div_assoc]

theorem bil_cont : Continuous (fun p : ℝ × ℝ => bil 1 p.1 p.2) := by
  have hi : Continuous (fun p : ℝ × ℝ => ∫ s, core p.1 p.2 s) := by
    apply continuous_of_dominated (bound := fun s => ‖weight s‖)
    · exact fun p => (core_cont _ _).aestronglyMeasurable
    · exact fun p => Filter.Eventually.of_forall (core_le _ _)
    · exact weight_int.norm
    · refine Filter.Eventually.of_forall fun s => ?_
      unfold core
      have := pulse_cont
      fun_prop
  exact hi.div_const _

namespace Leak

/- The two Cauchy densities control the convolution uniformly in the shift. -/

lemma pair_estimate {u d R r : ℝ} (hd : |d| ≤ R) {y : ℂ}
    (hy : ‖y‖ ≤ 3*r) (hdy : |u-d| * ‖y‖ ≤ 6*r) :
    (1 + u^2) * (‖pulse 1 u‖ * ‖y‖) ≤ (15 + 6*R)*r := by
  have hR := (abs_nonneg _).trans hd
  have hu : |u| * ‖y‖ ≤ (6 + 3*R)*r := by
    calc
      _ ≤ (|u-d| + R) * ‖y‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        calc
          _ = |u-d+d| := by rw [sub_add_cancel]
          _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl hd)
      _ ≤ 6*r + R * (3*r) := by
        rw [add_mul]
        exact add_le_add hdy (mul_le_mul_of_nonneg_left hy hR)
      _ = _ := by ring
  have ha := (mul_le_of_le_one_left (norm_nonneg y) (pulse_le u)).trans hy
  have hb := mul_le_mul (pulse_decay u) hu (by positivity) (by norm_num)
  rw [mul_mul_mul_comm, ← sq, sq_abs] at hb
  linarith

lemma core_majorant {v s A : ℝ} {y : ℂ}
    (hp : (1 + (v-s)^2) * (‖pulse 1 (v-s)‖ * ‖y‖) ≤ A) :
    ‖weight s * pulse 1 (v-s) * star y‖ ≤
      10 * A / (1 + v^2) * ((1 + s^2)⁻¹ + (1 + (v-s)^2)⁻¹) := by
  have h₁ : 0 < 1 + s^2 := by positivity
  have h₂ : 0 < 1 + (v-s)^2 := by positivity
  have h₃ : 0 < 1 + v^2 := by positivity
  have hA : 0 ≤ A := le_trans (by positivity) hp
  have hv : 1 + v^2 ≤ 2 * ((1 + s^2) + (1 + (v-s)^2)) := by
    nlinarith [sq_nonneg (v - 2*s)]
  have hprod := mul_le_mul (weight_decay s) hp (by positivity) (by norm_num)
  rw [mul_mul_mul_comm] at hprod
  rw [norm_mul, norm_mul, norm_star, mul_assoc]
  calc
    _ ≤ 5*A / ((1 + s^2) * (1 + (v-s)^2)) := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact hprod
    _ ≤ _ := by
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left hv hA]

lemma integral_bound (v A : ℝ) (f : ℝ → ℂ)
    (hf : ∀ s, ‖f s‖ ≤ 10 * A / (1 + v^2) *
      ((1 + s^2)⁻¹ + (1 + (v-s)^2)⁻¹)) :
    ‖(∫ s, f s) / ((2*Real.pi : ℝ) : ℂ)‖ ≤ 10 * A / (1 + v^2) := by
  let g : ℝ → ℝ := fun s => (1 + s^2)⁻¹
  have hg : Integrable g := integrable_inv_one_add_sq
  have hp : 0 < 2 * Real.pi := by positivity
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, div_le_iff₀ hp]
  refine (norm_integral_le_of_norm_le
    ((hg.add (hg.comp_sub_left v)).const_mul (10 * A / (1 + v^2)))
    (Filter.Eventually.of_forall hf)).trans (le_of_eq ?_)
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add hg (hg.comp_sub_left v),
    integral_sub_left_eq_self g volume v, show (∫ s, g s) = Real.pi from integral_univ_inv_one_add_sq,
    two_mul]

lemma shifted_bound {d R r : ℝ} (hd : |d| ≤ R) (v : ℝ) (y : ℝ → ℂ)
    (hy : ∀ s, ‖y s‖ ≤ 3*r) (hdy : ∀ s, |(v-s)-d| * ‖y s‖ ≤ 6*r) :
    ‖(∫ s, weight s * pulse 1 (v-s) * star (y s)) / ((2*Real.pi : ℝ) : ℂ)‖ ≤
      10 * (15 + 6*R) / (1 + v^2) * r := by
  rw [div_mul_eq_mul_div, mul_assoc (10 : ℝ)]
  apply integral_bound
  intro s
  exact core_majorant (pair_estimate hd (hy s) (hdy s))

end Leak

theorem regular_slice (m : ℕ) : ∃ k : ℝ, 0 < k ∧ RegularSlice m k := by
  have hc : 0 ≤ C m := by unfold C B; positivity
  refine ⟨10 * (15 + 6*C m), by positivity, ?_⟩
  intro v d hd
  constructor
  · have h := shifted_bound (r := 1) hd v (fun s => pulse 1 (v-d-s))
      (fun s => (pulse_le _).trans (by norm_num)) (by
        intro s
        rw [sub_right_comm v s d]
        exact (pulse_decay _).trans (by norm_num))
    rw [mul_one] at h
    exact h
  intro d' hd'
  change ‖(∫ s, core v (v-d) s) / ((2*Real.pi : ℝ) : ℂ) -
      (∫ s, core v (v-d') s) / ((2*Real.pi : ℝ) : ℂ)‖ ≤ _
  rw [← sub_div, ← integral_sub (core_int _ _) (core_int _ _)]
  simp only [core, ← mul_sub, ← star_sub]
  apply shifted_bound hd
  · intro s
    refine (pulse_lip _ _).trans ?_
    rw [show v-d-s - (v-d'-s) = -(d-d') by ring, abs_neg]
  · intro s
    rw [sub_right_comm v s d]
    refine (pulse_lip_decay _ _).trans ?_
    rw [show v-d-s - (v-d'-s) = -(d-d') by ring, abs_neg]

namespace Leak

open Set

def low (z : ℝ) := max 2 (2-z)
def high (z : ℝ) := min 3 (3-z)

lemma gap (z : ℝ) : high z - low z = 1 - |z| := by
  unfold high low
  rcases le_total 0 z with hz | hz
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonneg hz]
    ring
  · rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonpos hz]
    ring

lemma low_le_high {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) : low z ≤ high z :=
  sub_nonneg.mp (by rw [gap]; exact sub_nonneg.mpr (abs_le.mpr hz))

lemma int_Icc {a b : ℝ} (hab : a ≤ b) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ t in a..b, f t) = ∫ t in Icc a b, f t := by
  rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

lemma box_int {f : ℝ → ℝ → ℂ} (hf : Continuous (Function.uncurry f)) (a b c d : ℝ) :
    Integrable (Function.uncurry f)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

/- Slice the square of the two pulse frequencies at their difference. -/
lemma box_diff {f : ℝ → ℝ → ℂ} (hf : Continuous (Function.uncurry f)) :
    (∫ b in (2 : ℝ)..3, ∫ a in (2 : ℝ)..3, f b (a-b)) =
      ∫ z in Icc (-1 : ℝ) 1, ∫ b in low z..high z, f b z := by
  let S : Set (ℝ × ℝ) := {p | p.1 + p.2 ∈ Icc 2 3}
  let g : ℝ → ℝ → ℂ := fun b z => S.indicator (Function.uncurry f) (b,z)
  have hS : MeasurableSet S :=
    measurableSet_Icc.preimage (measurable_fst.add measurable_snd)
  have hg : Integrable (Function.uncurry g)
      ((volume.restrict (Icc 2 3)).prod (volume.restrict (Icc (-1) 1))) :=
    (box_int hf 2 3 (-1) 1).indicator hS
  have h23 : (2 : ℝ) ≤ 3 := by norm_num
  rw [int_Icc h23]
  calc
    _ = ∫ b in Icc (2 : ℝ) 3, ∫ z in Icc (-1 : ℝ) 1, g b z := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro b hb
      have hcut : g b = (Icc (2-b) (3-b)).indicator (f b) := by
        funext z
        simp only [g, S, Set.indicator, mem_ofPred_eq, mem_Icc, Function.uncurry,
          sub_le_iff_le_add, le_sub_iff_add_le, add_comm b z]
      have hsub : Icc (2-b) (3-b) ⊆ Icc (-1 : ℝ) 1 :=
        Icc_subset_Icc (by linarith [hb.2]) (by linarith [hb.1])
      change (∫ a in (2 : ℝ)..3, f b (a-b)) = ∫ z in Icc (-1 : ℝ) 1, g b z
      rw [intervalIntegral.integral_comp_sub_right (f b) b, int_Icc (sub_le_sub_right h23 b),
        hcut, setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub]
    _ = ∫ z in Icc (-1 : ℝ) 1, ∫ b in Icc (2 : ℝ) 3, g b z :=
      integral_integral_swap hg
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro z hz
      have hcut : (fun b => g b z) = (Icc (2-z) (3-z)).indicator (fun b => f b z) := by
        funext b
        simp only [g, S, Set.indicator, mem_ofPred_eq, mem_Icc, Function.uncurry,
          sub_le_iff_le_add, le_sub_iff_add_le]
      change (∫ b in Icc (2 : ℝ) 3, g b z) = ∫ b in low z..high z, f b z
      rw [hcut, setIntegral_indicator measurableSet_Icc, Icc_inter_Icc]
      exact (int_Icc (low_le_high hz) (fun b => f b z)).symm

lemma interval_cont {X E : Type} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → ℝ → E} (hf : Continuous (Function.uncurry f))
    {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => ∫ t in a x..b x, f x t) := by
  have h (x : X) : Continuous (f x) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have he (x : X) : (∫ t in a x..b x, f x t) =
      (∫ t in (0 : ℝ)..b x, f x t) - (∫ t in (0 : ℝ)..a x, f x t) :=
    (intervalIntegral.integral_interval_sub_left ((h x).intervalIntegrable _ _)
      ((h x).intervalIntegrable _ _)).symm
  simp_rw [he]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf hb).sub
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf ha)

def strip (z d : ℝ) : ℂ := ∫ b in low z..high z, e (-d*b)

lemma strip_cont : Continuous (fun p : ℝ × ℝ => strip p.1 p.2) := by
  unfold strip low high
  apply interval_cont
  · have := e_cont
    unfold Function.uncurry
    fun_prop
  · fun_prop
  · fun_prop

lemma strip_left_cont (d : ℝ) : Continuous (fun z => strip z d) :=
  strip_cont.comp₂ (e := fun z : ℝ => z) continuous_id (f := fun _ => d) continuous_const

lemma star_pulse (t : ℝ) : star (pulse 1 t) = pulse 1 (-t) := by
  rw [pulse_one, pulse_one, star_mul, ← e_neg, Complex.star_def,
    Complex.conj_ofReal, neg_div, Real.sinc_neg]
  ring_nf

lemma pulse_pair (v d : ℝ) :
    pulse 1 v * star (pulse 1 (v-d)) =
      ∫ z in Icc (-1 : ℝ) 1, strip z d * e (-v*z) := by
  let f : ℝ → ℝ → ℂ := fun b z => e (-d*b) * e (-v*z)
  have hf : Continuous (Function.uncurry f) := by
    have := e_cont
    unfold Function.uncurry f
    fun_prop
  have he (b a : ℝ) : e (-v*a) * e (- -(v-d)*b) = f b (a-b) := by
    unfold f
    rw [← e_add, ← e_add]
    ring_nf
  rw [star_pulse, pulse_int, pulse_int, ← intervalIntegral.integral_const_mul]
  simp_rw [← intervalIntegral.integral_mul_const, he]
  rw [box_diff hf]
  simp only [strip, f, intervalIntegral.integral_mul_const]

/- Recover the triangular weight by Fourier inversion at angular frequency. -/

open scoped FourierTransform

def tent (z : ℝ) : ℝ := max (1 - |z|) 0

lemma tent_cont : Continuous tent := by unfold tent; fun_prop

lemma tent_band {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) : tent z = 1 - |z| :=
  max_eq_left (sub_nonneg.mpr (abs_le.mpr hz))

lemma tent_out {z : ℝ} (hz : z ∉ Icc (-1 : ℝ) 1) : tent z = 0 := by
  have hz' : 1 < |z| := lt_of_not_ge fun h => hz (abs_le.mp h)
  exact max_eq_right (sub_nonpos.mpr hz'.le)

def tentC (z : ℝ) : ℂ := tent z

lemma tentC_cont : Continuous tentC := Complex.continuous_ofReal.comp tent_cont

lemma tentC_int : Integrable tentC := by
  refine tentC_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_)
  intro z hz
  by_contra h
  exact hz (by simp [tentC, tent_out h])

lemma weight_repr (s : ℝ) :
    weight s = ∫ z, tentC z * e (-s*z) := by
  have hp := pulse_pair s 0
  rw [sub_zero, Complex.star_def, Complex.mul_conj] at hp
  rw [weight, hp]
  symm
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Icc (-1 : ℝ) 1) (f := fun z => tentC z * e (-s*z))
    (by intro z hz; simp [tentC, tent_out hz])]
  apply setIntegral_congr_fun measurableSet_Icc
  intro z hz
  simp [strip, e, intervalIntegral.integral_const, Complex.real_smul, gap, tentC, tent_band hz]

lemma tent_fourier :
    𝓕 tentC = (fun t : ℝ => weight (2*Real.pi*t)) := by
  funext t
  rw [Real.fourier_real_eq_integral_exp_smul, weight_repr]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  change Complex.exp (↑(-2 * Real.pi * z * t) * Complex.I) • tentC z =
    tentC z * e (-(2*Real.pi*t)*z)
  rw [smul_eq_mul, mul_comm _ (tentC z), e, mul_comm Complex.I,
    show -2 * Real.pi * z * t = -(2*Real.pi*t)*z by ring]

lemma weight_transform (z : ℝ) :
    (∫ s, weight s * e (s*z)) / ((2*Real.pi : ℝ) : ℂ) = tentC z := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have ht : Integrable (𝓕 tentC) := by
    rw [tent_fourier]
    exact weight_int.comp_mul_left' hπ.ne'
  have hi := congrFun (tentC_cont.fourierInv_fourier_eq tentC_int ht) z
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul, tent_fourier] at hi
  calc
    _ = ∫ t, weight (2*Real.pi*t) * e (2*Real.pi*t*z) := by
      rw [Measure.integral_comp_mul_left (fun s => weight s * e (s*z)) (2*Real.pi),
        abs_of_pos (inv_pos.mpr hπ), Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
    _ = _ := by
      refine Eq.trans ?_ hi
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun t => ?_
      change weight (2*Real.pi*t) * e (2*Real.pi*t*z) =
        Complex.exp (↑(-2 * Real.pi * t * -z) * Complex.I) • weight (2*Real.pi*t)
      rw [smul_eq_mul, mul_comm (weight _), e, mul_comm Complex.I,
        show -2 * Real.pi * t * -z = 2*Real.pi*t*z by ring]

lemma average_phase (a : ℝ → ℂ) (ha : Continuous a) :
    (∫ s, ∫ z in Icc (-1 : ℝ) 1, weight s * e (s*z) * a z) / ((2*Real.pi : ℝ) : ℂ) =
      ∫ z in Icc (-1 : ℝ) 1, tentC z * a z := by
  have hc : Continuous (fun p : ℝ × ℝ => weight p.1 * e (p.1*p.2) * a p.2) := by
    have hw := weight_cont
    have he := e_cont
    fun_prop
  have ha' : Integrable a (volume.restrict (Icc (-1 : ℝ) 1)) := ha.integrableOn_Icc
  have hi : Integrable (Function.uncurry (fun s z : ℝ => weight s * e (s*z) * a z))
      (volume.prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
    refine (weight_int.norm.mul_prod ha'.norm).mono'
      hc.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun p => ?_
    simp only [Function.uncurry, norm_mul, e_norm, mul_one, le_refl]
  rw [integral_integral_swap hi, ← integral_div]
  apply setIntegral_congr_fun measurableSet_Icc
  intro z hz
  change (∫ s, weight s * e (s*z) * a z) / ((2*Real.pi : ℝ) : ℂ) = tentC z * a z
  rw [integral_mul_const, mul_div_right_comm, weight_transform]

lemma bil_repr (v d : ℝ) :
    bil 1 v (v-d) =
      ∫ z in Icc (-1 : ℝ) 1, tentC z * strip z d * e (-v*z) := by
  let a : ℝ → ℂ := fun z => strip z d * e (-v*z)
  have ha : Continuous a :=
    (strip_left_cont d).mul
      (e_cont.comp (by fun_prop : Continuous fun z : ℝ => -v*z))
  have hh (s : ℝ) : (Complex.normSq (pulse 1 s) : ℂ) * pulse 1 (v-s) *
      star (pulse 1 (v-d-s)) =
      ∫ z in Icc (-1 : ℝ) 1, weight s * e (s*z) * a z := by
    rw [mul_assoc, sub_right_comm v d s, pulse_pair, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro z hz
    dsimp only
    rw [show -(v-s)*z = s*z + -v*z by ring, e_add]
    unfold weight a
    ring
  unfold bil
  simp_rw [hh]
  rw [average_phase a ha]
  simp only [a, mul_assoc]

/- Combining the two shifts gives a real multiplier on the closed band. -/

def cosStrip (z d : ℝ) : ℝ :=
  ∫ b in low z..high z, 2 * Real.cos (d*b)

lemma cosStrip_cont : Continuous (fun p : ℝ × ℝ => cosStrip p.1 p.2) := by
  unfold cosStrip low high
  apply interval_cont
  · unfold Function.uncurry
    fun_prop
  · fun_prop
  · fun_prop

lemma symmetric_strip (z d : ℝ) : strip z d + strip z (-d) = (cosStrip z d : ℂ) := by
  have hc (t : ℝ) : Continuous (fun b : ℝ => e (-t*b)) :=
    e_cont.comp (by fun_prop : Continuous (fun b : ℝ => -t*b))
  unfold strip cosStrip
  rw [← intervalIntegral.integral_add ((hc d).intervalIntegrable _ _)
    ((hc (-d)).intervalIntegrable _ _), ← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro b hb
  dsimp only
  rw [neg_neg, neg_mul, e, e, Complex.ofReal_neg, mul_comm Complex.I,
    mul_comm Complex.I, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    Complex.ofReal_mul 2, Complex.ofReal_ofNat, Complex.ofReal_cos]
  ring

lemma symmetric_bil (v d : ℝ) :
    bil 1 v (v-d) + bil 1 v (v+d) =
      ∫ z in Icc (-1 : ℝ) 1, tentC z * (cosStrip z d : ℂ) * e (-v*z) := by
  have hi (t : ℝ) : IntegrableOn (fun z => tentC z * strip z t * e (-v*z))
      (Icc (-1 : ℝ) 1) := by
    exact ((tentC_cont.mul (strip_left_cont t)).mul
      (e_cont.comp (by fun_prop : Continuous (fun z : ℝ => -v*z)))).integrableOn_Icc
  rw [← sub_neg_eq_add v d, bil_repr, bil_repr, ← integral_add (hi d) (hi (-d))]
  apply setIntegral_congr_fun measurableSet_Icc
  intro z hz
  dsimp only
  rw [← add_mul, ← mul_add, symmetric_strip]

def multiplier (m : ℕ) (z : ℝ) : ℝ :=
  B m * tent z * ∫ d in B m..C m, cosStrip z d

lemma multiplier_cont (m : ℕ) : Continuous (multiplier m) := by
  unfold multiplier
  apply (continuous_const.mul tent_cont).mul
  exact interval_cont (f := cosStrip) cosStrip_cont continuous_const continuous_const

lemma multiplier_support (m : ℕ) :
    Function.support (multiplier m) ⊆ Icc (-1 : ℝ) 1 := by
  intro z hz
  by_contra h
  exact hz (by simp [multiplier, tent_out h])

lemma B_le_C (m : ℕ) : B m ≤ C m := by
  unfold C
  exact le_add_of_nonneg_right (by positivity)

lemma multiplier_repr (m : ℕ) (v : ℝ) :
    (B m : ℂ) * ann m v =
      ∫ z in Icc (-1 : ℝ) 1, (multiplier m z : ℂ) * e (-v*z) := by
  let f (d z : ℝ) := tentC z * (cosStrip z d : ℂ) * e (-v*z)
  have hc : Continuous (Function.uncurry f) := by
    have h : Continuous (fun p : ℝ × ℝ => cosStrip p.2 p.1) :=
      cosStrip_cont.comp₂ continuous_snd continuous_fst
    have ht := tentC_cont
    have he := e_cont
    unfold Function.uncurry f
    fun_prop
  unfold ann
  rw [← integral_Icc_eq_integral_Ioc]
  simp_rw [symmetric_bil]
  rw [integral_integral_swap (box_int hc (B m) (C m) (-1) 1), ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro z hz
  dsimp only [f, multiplier, tentC]
  rw [integral_mul_const, integral_const_mul, integral_complex_ofReal, int_Icc (B_le_C m)]
  push_cast
  ring

/- On the subband the upper endpoint traverses nearly one full turn,
   while the contribution from the lower endpoint stays positive. -/
def wave (a d : ℝ) : ℝ := Real.sin (a*d)

def mainTerm (z d : ℝ) : ℝ := 2 * (wave (3-z) d - wave 2 d)

lemma wave_cont (a : ℝ) : Continuous (wave a) := by unfold wave; fun_prop

lemma main_cont (z : ℝ) : Continuous (mainTerm z) :=
  continuous_const.mul ((wave_cont _).sub (wave_cont _))

lemma wave_int {a : ℝ} (ha : a ≠ 0) (m : ℕ) :
    (∫ d in B m..C m, wave a d) =
      (Real.cos (a * B m) - Real.cos (a * C m)) / a := by
  unfold wave
  rw [intervalIntegral.integral_comp_mul_left Real.sin ha, integral_sin,
    smul_eq_mul, div_eq_inv_mul]

lemma low_turn (m : ℕ) :
    1/4 ≤ (∫ d in B m..C m, wave 2 d) ∧ (∫ d in B m..C m, wave 2 d) ≤ 1 := by
  have hb : 2 * B m = (↑(2*m) : ℝ) * (2 * Real.pi) := by
    unfold B
    push_cast
    ring
  have hc : 2 * C m = (2 * Real.pi - 2 * Real.pi / 5) +
      (↑(2*m) : ℝ) * (2 * Real.pi) := by
    unfold C
    rw [← hb]
    ring
  have hcos : Real.cos (2 * Real.pi / 5) ≤ 1/2 := by
    rw [← Real.cos_pi_div_three]
    apply Real.cos_le_cos_of_nonneg_of_le_pi <;> linarith [Real.pi_pos]
  rw [wave_int (by norm_num : (2:ℝ) ≠ 0), hb, hc, Real.cos_nat_mul_two_pi,
    Real.cos_add_nat_mul_two_pi, Real.cos_two_pi_sub]
  constructor <;> linarith [Real.neg_one_le_cos (2 * Real.pi / 5)]

lemma ann_width (m : ℕ) : |C m - B m| ≤ 4 := by
  unfold C
  rw [add_sub_cancel_left, abs_of_pos (by positivity)]
  linarith [Real.pi_lt_four]

lemma high_turn (m : ℕ) {z : ℝ} (hz : z ∈ subband) :
    |∫ d in B m..C m, wave (3-z) d| ≤ 1/100 := by
  have hpos : 1 ≤ 3-z := by linarith [hz.2]
  have hclose : |z - 5/10| ≤ 1/1000 := by
    rw [abs_le]
    constructor <;> linarith [hz.1, hz.2]
  have he : |(3-z) * B m + 2*Real.pi - (3-z) * C m| ≤ 1/100 := by
    rw [show (3-z) * B m + 2*Real.pi - (3-z) * C m =
      (z-5/10) * (C m - B m) by unfold C; ring, abs_mul]
    exact (mul_le_mul hclose (ann_width m) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have ha := Real.abs_cos_sub_cos_le ((3-z) * B m + 2*Real.pi) ((3-z) * C m)
  rw [Real.cos_add_two_pi] at ha
  rw [wave_int (by linarith : 3-z ≠ 0), abs_div, abs_of_pos (by linarith : 0 < 3-z),
    div_le_iff₀ (by linarith : 0 < 3-z)]
  exact (ha.trans he).trans (by linarith)

lemma main_bounds (m : ℕ) {z : ℝ} (hz : z ∈ subband) :
    -3 ≤ (∫ d in B m..C m, mainTerm z d) ∧
      (∫ d in B m..C m, mainTerm z d) ≤ -0.48 := by
  unfold mainTerm
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    ((wave_cont _).intervalIntegrable _ _) ((wave_cont _).intervalIntegrable _ _)]
  obtain ⟨h₁, h₂⟩ := abs_le.mp (high_turn m hz)
  obtain ⟨h₃, h₄⟩ := low_turn m
  constructor <;> linarith

lemma main_le (z d : ℝ) : |mainTerm z d| ≤ 4 := by
  unfold mainTerm wave
  rw [abs_le]
  constructor <;> linarith [Real.sin_le_one ((3-z)*d), Real.neg_one_le_sin ((3-z)*d),
    Real.sin_le_one (2*d), Real.neg_one_le_sin (2*d)]

lemma cosStrip_eval {z d : ℝ} (hz : z ∈ subband) (hd : 0 < d) :
    cosStrip z d = mainTerm z d / d := by
  have hlow : low z = 2 := max_eq_left (by linarith [hz.1])
  have hhigh : high z = 3-z := min_eq_right (by linarith [hz.1])
  unfold cosStrip mainTerm wave
  rw [hlow, hhigh, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left Real.cos hd.ne', integral_cos, smul_eq_mul,
    mul_comm d (3-z), mul_comm d 2]
  ring

lemma point_error {m : ℕ} (hm : 400 ≤ B m) {z d : ℝ} (hz : z ∈ subband)
    (hd : d ∈ Ioc (B m) (C m)) :
    ‖B m * cosStrip z d - mainTerm z d‖ ≤ 0.04 := by
  have hd' : 0 < d := by linarith [hd.1]
  have hr : |B m / d - 1| ≤ 1/100 := by
    have hw := (abs_le.mp (ann_width m)).2
    rw [abs_le, le_sub_iff_add_le, le_div_iff₀ hd', sub_le_iff_le_add, div_le_iff₀ hd']
    constructor <;> linarith [hd.1, hd.2]
  rw [Real.norm_eq_abs, cosStrip_eval hz hd',
    show B m * (mainTerm z d / d) - mainTerm z d =
      (B m / d - 1) * mainTerm z d by ring, abs_mul]
  exact (mul_le_mul hr (main_le z d) (abs_nonneg _) (by norm_num)).trans (by norm_num)

lemma integral_error {m : ℕ} (hm : 400 ≤ B m) {z : ℝ} (hz : z ∈ subband) :
    |B m * (∫ d in B m..C m, cosStrip z d) -
      (∫ d in B m..C m, mainTerm z d)| ≤ 0.16 := by
  have hc : Continuous (cosStrip z) :=
    cosStrip_cont.comp₂ (e := fun _ : ℝ => z) continuous_const (f := fun d => d) continuous_id
  have hBC : Continuous (fun d => B m * cosStrip z d) := continuous_const.mul hc
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    (hBC.intervalIntegrable _ _) ((main_cont z).intervalIntegrable _ _),
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 0.04) ?_).trans ?_
  · intro d hd
    rw [uIoc_of_le (B_le_C m)] at hd
    exact point_error hm hz hd
  · linarith [ann_width m]

lemma multiplier_bounds {m : ℕ} (hm : 400 ≤ B m) {z : ℝ} (hz : z ∈ subband) :
    -100 ≤ multiplier m z ∧ multiplier m z ≤ -0.01 := by
  obtain ⟨h₁, h₂⟩ := main_bounds m hz
  obtain ⟨h₃, h₄⟩ := abs_le.mp (integral_error hm hz)
  have hz₁ : 0.499 ≤ z := hz.1
  have hz₂ : z ≤ 0.501 := hz.2
  have ht : tent z = 1 - z := by
    rw [tent, abs_of_nonneg (by linarith : 0 ≤ z), max_eq_left (by linarith)]
  have hL : -4 ≤ B m * ∫ d in B m..C m, cosStrip z d := by linarith
  have hU : B m * (∫ d in B m..C m, cosStrip z d) ≤ -0.3 := by linarith
  rw [multiplier, ht, mul_comm (B m), mul_assoc]
  have h : 0 ≤ 1-z := by linarith
  constructor
  · exact le_trans (by linarith) (mul_le_mul_of_nonneg_left hL h)
  · exact (mul_le_mul_of_nonneg_left hU h).trans (by linarith)

end Leak

open Filter

theorem spectral_annulus : ∀ᶠ m : ℕ in Filter.atTop, ∃ M, Spectral m M := by
  refine eventually_atTop.2 ⟨100, ?_⟩
  intro m hm
  have hm' : (100 : ℝ) ≤ m := by exact_mod_cast hm
  have hb : 400 ≤ B m := by
    unfold B
    nlinarith [Real.pi_gt_three]
  exact ⟨Leak.multiplier m, Leak.multiplier_cont m, Leak.multiplier_support m,
    fun _ hz => Leak.multiplier_bounds hb hz, Leak.multiplier_repr m⟩

end Annulus
