import Mathlib
import Conjectures.TriangleLogSaving.Bk01.Core

namespace Bk01Proof

open scoped Classical
open MeasureTheory Filter Topology Complex

/-! ### Part 3: Integral operator `Top g` dividing `Ffn u s` by `s^2 + g^2` -/

private noncomputable def Aop (g : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Set.Ioi x, Real.sin (g * t) * u t

private noncomputable def Bop (g : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Set.Ioi x, Real.cos (g * t) * u t

private noncomputable def Top (g : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / g) * (Real.cos (g * x) * Aop g u x - Real.sin (g * x) * Bop g u x)

private noncomputable def Vop (g : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(Real.sin (g * x) * Aop g u x + Real.cos (g * x) * Bop g u x)

private lemma Nice.integrable_trig {u : ℝ → ℝ} (hu : Nice u) (g : ℝ) :
    Integrable (fun t : ℝ => Real.sin (g * t) * u t) ∧
    Integrable (fun t : ℝ => Real.cos (g * t) * u t) ∧
    Integrable (fun t : ℝ => |u t|) := by
  have ⟨_, hcd, C, hC, hbd⟩ := hu
  obtain ⟨C0, hC0, hdec⟩ := phi_rapid_decay 1
  have hdom : Integrable (fun t : ℝ => (C * C0) * Real.exp (-|t|)) :=
    integrable_exp_neg_abs'.const_mul _
  have hu_cont : Continuous u := (hcd 0).continuous
  have h1 : Integrable (fun t : ℝ => |u t|) := by
    refine hdom.mono' hu_cont.abs.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    calc
      |u t| ≤ C * phi t := hbd t
      _ ≤ C * (C0 * Real.exp (-1 * |t|)) := mul_le_mul_of_nonneg_left (hdec t) hC.le
      _ = C * C0 * Real.exp (-|t|) := by ring_nf
  have h2 : Integrable (fun t : ℝ => Real.sin (g * t) * u t) := by
    refine h1.mono' ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hu_cont).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  have h3 : Integrable (fun t : ℝ => Real.cos (g * t) * u t) := by
    refine h1.mono' ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hu_cont).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  exact ⟨h2, h3, h1⟩

private lemma Top_eq_integral {u : ℝ → ℝ} (hu : Nice u) (g x : ℝ) :
    Top g u x = (1 / g) * ∫ t in Set.Ioi x, Real.sin (g * (t - x)) * u t := by
  obtain ⟨hsin, hcos, _⟩ := hu.integrable_trig g
  unfold Top Aop Bop
  congr 1
  have hEq : (fun t : ℝ => Real.sin (g * (t - x)) * u t) =
      (fun t : ℝ => Real.cos (g * x) * (Real.sin (g * t) * u t) -
        Real.sin (g * x) * (Real.cos (g * t) * u t)) := by
    funext t; rw [mul_sub, Real.sin_sub]; ring
  rw [hEq, integral_sub (hsin.integrableOn.const_mul _) (hcos.integrableOn.const_mul _),
    integral_const_mul, integral_const_mul]

private lemma Vop_eq_integral {u : ℝ → ℝ} (hu : Nice u) (g x : ℝ) :
    Vop g u x = -∫ t in Set.Ioi x, Real.cos (g * (t - x)) * u t := by
  obtain ⟨hsin, hcos, _⟩ := hu.integrable_trig g
  unfold Vop Aop Bop
  congr 1
  have hEq : (fun t : ℝ => Real.cos (g * (t - x)) * u t) =
      (fun t : ℝ => Real.sin (g * x) * (Real.sin (g * t) * u t) +
        Real.cos (g * x) * (Real.cos (g * t) * u t)) := by
    funext t; rw [mul_sub, Real.cos_sub]; ring
  rw [hEq, integral_add (hsin.integrableOn.const_mul _) (hcos.integrableOn.const_mul _),
    integral_const_mul, integral_const_mul]

private lemma integral_sin_even_eq_zero {u : ℝ → ℝ} (hu : Nice u) (g : ℝ) :
    (∫ t : ℝ, Real.sin (g * t) * u t) = 0 := by
  have hchg := integral_neg_arg (fun t : ℝ => Real.sin (g * t) * u t)
  have hEq : (fun t : ℝ => Real.sin (g * -t) * u (-t)) =
      (fun t : ℝ => -(Real.sin (g * t) * u t)) := by
    funext t; rw [mul_neg, Real.sin_neg, hu.1 t]; ring
  rw [hEq, integral_neg] at hchg
  linarith

private lemma integral_cos_eq_Ffn_re {u : ℝ → ℝ} (hu : Nice u) (g : ℝ) :
    (∫ t : ℝ, Real.cos (g * t) * u t) = (Ffn u (Complex.I * g)).re := by
  unfold Ffn Jfn
  have hint := hu.integrable_J (Complex.I * g) 0
  have hre := Complex.reCLM.integral_comp_comm hint
  change (∫ x : ℝ, ((x : ℂ) ^ 0 * Complex.exp (Complex.I * (g : ℂ) * (x : ℂ)) * (u x : ℂ)).re) =
    (∫ x : ℝ, (x : ℂ) ^ 0 * Complex.exp (Complex.I * (g : ℂ) * (x : ℂ)) * (u x : ℂ)).re at hre
  rw [← hre]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [pow_zero, one_mul, mul_assoc, show (g : ℂ) * (x : ℂ) = ((g * x : ℝ) : ℂ) by push_cast; rfl,
    mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

private lemma Top_even {u : ℝ → ℝ} (hu : Nice u) {g : ℝ} (hF : Ffn u (Complex.I * g) = 0) :
    isEven (Top g u) := by
  intro x
  obtain ⟨hsin, hcos, _⟩ := hu.integrable_trig g
  rw [Top_eq_integral hu g (-x), Top_eq_integral hu g x]
  have h1 : (∫ t in Set.Ioi (-x), Real.sin (g * (t - -x)) * u t) =
      -∫ t in Set.Iio x, Real.sin (g * (t - x)) * u t := by
    rw [integral_Ioi_neg_arg x (fun t => Real.sin (g * (t - -x)) * u t), ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Iio fun t _ => ?_
    rw [hu.1 t, show g * (-t - -x) = -(g * (t - x)) by ring, Real.sin_neg]; ring
  have hEq : (fun t : ℝ => Real.sin (g * (t - x)) * u t) =
      (fun t : ℝ => Real.cos (g * x) * (Real.sin (g * t) * u t) -
        Real.sin (g * x) * (Real.cos (g * t) * u t)) := by
    funext t; rw [mul_sub, Real.sin_sub]; ring
  have hsum_int : Integrable (fun t : ℝ => Real.sin (g * (t - x)) * u t) := by
    rw [hEq]; exact (hsin.const_mul _).sub (hcos.const_mul _)
  have hsplit := integral_Iic_add_Ioi' hsum_int x
  have hIio : (∫ t in Set.Iio x, Real.sin (g * (t - x)) * u t) =
      ∫ t in Set.Iic x, Real.sin (g * (t - x)) * u t :=
    setIntegral_congr_set Iio_ae_eq_Iic
  have htot : (∫ t : ℝ, Real.sin (g * (t - x)) * u t) = 0 := by
    rw [hEq, integral_sub (hsin.const_mul _) (hcos.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_sin_even_eq_zero hu g, integral_cos_eq_Ffn_re hu g, hF, Complex.zero_re,
      mul_zero, mul_zero, sub_zero]
  rw [h1, show (-∫ t in Set.Iio x, Real.sin (g * (t - x)) * u t) =
      ∫ t in Set.Ioi x, Real.sin (g * (t - x)) * u t by linarith]

private lemma Vop_odd {u : ℝ → ℝ} (hu : Nice u) {g : ℝ} (hF : Ffn u (Complex.I * g) = 0) (x : ℝ) :
    Vop g u (-x) = -Vop g u x := by
  obtain ⟨hsin, hcos, _⟩ := hu.integrable_trig g
  rw [Vop_eq_integral hu g (-x), Vop_eq_integral hu g x]
  have h1 : (∫ t in Set.Ioi (-x), Real.cos (g * (t - -x)) * u t) =
      ∫ t in Set.Iio x, Real.cos (g * (t - x)) * u t := by
    rw [integral_Ioi_neg_arg x (fun t => Real.cos (g * (t - -x)) * u t)]
    refine setIntegral_congr_fun measurableSet_Iio fun t _ => ?_
    rw [hu.1 t, show g * (-t - -x) = -(g * (t - x)) by ring, Real.cos_neg]
  rw [h1]
  have hEq : (fun t : ℝ => Real.cos (g * (t - x)) * u t) =
      (fun t : ℝ => Real.sin (g * x) * (Real.sin (g * t) * u t) +
        Real.cos (g * x) * (Real.cos (g * t) * u t)) := by
    funext t; rw [mul_sub, Real.cos_sub]; ring
  have hsum_int : Integrable (fun t : ℝ => Real.cos (g * (t - x)) * u t) := by
    rw [hEq]; exact (hsin.const_mul _).add (hcos.const_mul _)
  have hsplit := integral_Iic_add_Ioi' hsum_int x
  have hIio : (∫ t in Set.Iio x, Real.cos (g * (t - x)) * u t) =
      ∫ t in Set.Iic x, Real.cos (g * (t - x)) * u t :=
    setIntegral_congr_set Iio_ae_eq_Iic
  have htot : (∫ t : ℝ, Real.cos (g * (t - x)) * u t) = 0 := by
    rw [hEq, integral_add (hsin.const_mul _) (hcos.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_sin_even_eq_zero hu g, integral_cos_eq_Ffn_re hu g, hF, Complex.zero_re,
      mul_zero, mul_zero, add_zero]
  linarith

private lemma Top_Vop_bounds {u : ℝ → ℝ} (hu : Nice u) {g : ℝ} (hg : 0 < g)
    (hF : Ffn u (Complex.I * g) = 0) :
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |Top g u x| ≤ C * phi x) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |Vop g u x| ≤ C * phi x) := by
  have ⟨_, _, Cu, hCu, hbd⟩ := hu
  obtain ⟨C2, hC2, htail⟩ := phi_tail_bound
  have hint_phi : Integrable phi := by
    obtain ⟨C0, hC0, hdec⟩ := phi_rapid_decay 1
    exact (integrable_exp_neg_abs'.const_mul C0).mono' (phi_contDiff 0).continuous.aestronglyMeasurable
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_pos (phi_pos t)]
        simpa using hdec t)
  constructor
  · refine ⟨Cu * C2 / g, by positivity, fun x => ?_⟩
    suffices hnn : ∀ y : ℝ, 0 ≤ y → |Top g u y| ≤ (Cu * C2 / g) * phi y by
      rcases le_total 0 x with hx | hx
      · exact hnn x hx
      · rw [← Top_even hu hF x, ← phi_even x]; exact hnn (-x) (by linarith)
    intro y hy
    rw [Top_eq_integral hu g y, abs_mul, abs_of_pos (one_div_pos.mpr hg)]
    have hle : |∫ t in Set.Ioi y, Real.sin (g * (t - y)) * u t| ≤ ∫ t in Set.Ioi y, Cu * phi t := by
      calc
        |∫ t in Set.Ioi y, Real.sin (g * (t - y)) * u t|
          ≤ ∫ t in Set.Ioi y, |Real.sin (g * (t - y)) * u t| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun t => Real.sin (g * (t - y)) * u t)
        _ ≤ ∫ t in Set.Ioi y, Cu * phi t := by
          refine setIntegral_mono_on ?_ (hint_phi.integrableOn.const_mul Cu) measurableSet_Ioi fun t _ => ?_
          · obtain ⟨hsin, hcos, _⟩ := hu.integrable_trig g
            have hEq : (fun t : ℝ => Real.sin (g * (t - y)) * u t) =
                (fun t : ℝ => Real.cos (g * y) * (Real.sin (g * t) * u t) -
                  Real.sin (g * y) * (Real.cos (g * t) * u t)) := by
              funext t; rw [mul_sub, Real.sin_sub]; ring
            have hInt : Integrable (fun t : ℝ => Real.sin (g * (t - y)) * u t) := by
              rw [hEq]; exact (hsin.const_mul _).sub (hcos.const_mul _)
            simpa only [Real.norm_eq_abs] using hInt.norm.integrableOn
          · rw [abs_mul]
            exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans (hbd t)
    rw [integral_const_mul] at hle
    have ht := htail y hy
    calc
      1 / g * |∫ t in Set.Ioi y, Real.sin (g * (t - y)) * u t|
        ≤ 1 / g * (Cu * ∫ t in Set.Ioi y, phi t) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ 1 / g * (Cu * (C2 * phi y)) := by gcongr
      _ = (Cu * C2 / g) * phi y := by ring
  · refine ⟨Cu * C2, by positivity, fun x => ?_⟩
    suffices hnn : ∀ y : ℝ, 0 ≤ y → |Vop g u y| ≤ (Cu * C2) * phi y by
      rcases le_total 0 x with hx | hx
      · exact hnn x hx
      · have hv := Vop_odd hu hF (-x)
        rw [neg_neg] at hv
        rw [hv, abs_neg, ← phi_even x]
        exact hnn (-x) (by linarith)
    intro y hy
    rw [Vop_eq_integral hu g y, abs_neg]
    have hle : |∫ t in Set.Ioi y, Real.cos (g * (t - y)) * u t| ≤ ∫ t in Set.Ioi y, Cu * phi t := by
      calc
        |∫ t in Set.Ioi y, Real.cos (g * (t - y)) * u t|
          ≤ ∫ t in Set.Ioi y, |Real.cos (g * (t - y)) * u t| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun t => Real.cos (g * (t - y)) * u t)
        _ ≤ ∫ t in Set.Ioi y, Cu * phi t := by
          refine setIntegral_mono_on ?_ (hint_phi.integrableOn.const_mul Cu) measurableSet_Ioi fun t _ => ?_
          · obtain ⟨hsin, hcos, _⟩ := hu.integrable_trig g
            have hEq : (fun t : ℝ => Real.cos (g * (t - y)) * u t) =
                (fun t : ℝ => Real.sin (g * y) * (Real.sin (g * t) * u t) +
                  Real.cos (g * y) * (Real.cos (g * t) * u t)) := by
              funext t; rw [mul_sub, Real.cos_sub]; ring
            have hInt : Integrable (fun t : ℝ => Real.cos (g * (t - y)) * u t) := by
              rw [hEq]; exact (hsin.const_mul _).add (hcos.const_mul _)
            simpa only [Real.norm_eq_abs] using hInt.norm.integrableOn
          · rw [abs_mul]
            exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hbd t)
    rw [integral_const_mul] at hle
    calc
      |∫ t in Set.Ioi y, Real.cos (g * (t - y)) * u t|
        ≤ Cu * ∫ t in Set.Ioi y, phi t := hle
      _ ≤ Cu * (C2 * phi y) := by gcongr; exact htail y hy
      _ = Cu * C2 * phi y := by ring

private lemma hasDerivAt_integral_Ioi {f : ℝ → ℝ} (hf_int : Integrable f) (hf_cont : Continuous f) (x : ℝ) :
    HasDerivAt (fun y => ∫ t in Set.Ioi y, f t) (-f x) x := by
  have hsplit : ∀ y : ℝ, (∫ t in Set.Ioi y, f t) =
      (∫ t : ℝ, f t) - (∫ t in (0 : ℝ)..y, f t) - ∫ t in Set.Iic (0 : ℝ), f t := by
    intro y
    have h1 := integral_Iic_add_Ioi' hf_int y
    have h2 := integral_Iic_add_Ioi' hf_int 0
    have h3 : (∫ t in Set.Iic y, f t) - (∫ t in Set.Iic (0 : ℝ), f t) = ∫ t in (0 : ℝ)..y, f t := by
      rcases le_total 0 y with hy | hy
      · rw [intervalIntegral.integral_of_le hy]
        have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 y) :=
          Set.disjoint_left.mpr fun t ht1 ht2 => not_lt.mpr (Set.mem_Iic.mp ht1) ht2.1
        have hunion : Set.Iic (0 : ℝ) ∪ Set.Ioc 0 y = Set.Iic y := Set.Iic_union_Ioc_eq_Iic hy
        have hadd := setIntegral_union hdisj measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn
        rw [hunion] at hadd
        linarith
      · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hy]
        have hdisj : Disjoint (Set.Iic y) (Set.Ioc y 0) :=
          Set.disjoint_left.mpr fun t ht1 ht2 => not_lt.mpr (Set.mem_Iic.mp ht1) ht2.1
        have hunion : Set.Iic y ∪ Set.Ioc y 0 = Set.Iic (0 : ℝ) := Set.Iic_union_Ioc_eq_Iic hy
        have hadd := setIntegral_union hdisj measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn
        rw [hunion] at hadd
        linarith
    linarith
  have hderiv : HasDerivAt (fun y => (∫ t : ℝ, f t) - (∫ t in (0 : ℝ)..y, f t) - ∫ t in Set.Iic (0 : ℝ), f t) (-f x) x := by
    have hd := intervalIntegral.integral_hasDerivAt_right (hf_int.intervalIntegrable (a := 0) (b := x))
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hf_cont.continuousAt
    have h1 := ((hasDerivAt_const x (∫ t : ℝ, f t)).fun_sub hd).fun_sub (hasDerivAt_const x (∫ t in Set.Iic (0 : ℝ), f t))
    convert h1 using 1; ring
  exact hderiv.congr_of_eventuallyEq (Eventually.of_forall hsplit)

private lemma hasDerivAt_Top_Vop {u : ℝ → ℝ} (hu : Nice u) {g : ℝ} (hg : 0 < g) (x : ℝ) :
    HasDerivAt (Top g u) (Vop g u x) x ∧
    HasDerivAt (Vop g u) (u x - g ^ 2 * Top g u x) x := by
  obtain ⟨hsin, hcos, _⟩ := hu.integrable_trig g
  have hu_cont : Continuous u := (hu.2.1 0).continuous
  have hA : HasDerivAt (Aop g u) (-(Real.sin (g * x) * u x)) x :=
    hasDerivAt_integral_Ioi hsin
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hu_cont) x
  have hB : HasDerivAt (Bop g u) (-(Real.cos (g * x) * u x)) x :=
    hasDerivAt_integral_Ioi hcos
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hu_cont) x
  have hcos_d : HasDerivAt (fun y => Real.cos (g * y)) (-Real.sin (g * x) * g) x := by
    simpa using ((hasDerivAt_id x).const_mul g).cos
  have hsin_d : HasDerivAt (fun y => Real.sin (g * y)) (Real.cos (g * x) * g) x := by
    simpa using ((hasDerivAt_id x).const_mul g).sin
  constructor
  · have hd := ((hcos_d.fun_mul hA).fun_sub (hsin_d.fun_mul hB)).const_mul (1 / g)
    have hEq : (fun y => 1 / g * (Real.cos (g * y) * Aop g u y - Real.sin (g * y) * Bop g u y)) = Top g u := rfl
    rw [hEq] at hd
    convert hd using 1
    unfold Vop
    field_simp [hg.ne']
    ring
  · have hd := ((hsin_d.fun_mul hA).fun_add (hcos_d.fun_mul hB)).fun_neg
    have hEq : (fun y => -(Real.sin (g * y) * Aop g u y + Real.cos (g * y) * Bop g u y)) = Vop g u := rfl
    rw [hEq] at hd
    convert hd using 1
    unfold Top
    have hsc : Real.sin (g * x) ^ 2 + Real.cos (g * x) ^ 2 = 1 := Real.sin_sq_add_cos_sq (g * x)
    field_simp [hg.ne']
    linear_combination -u x * hsc

private lemma Top_contDiff {u : ℝ → ℝ} (hu : Nice u) {g : ℝ} (hg : 0 < g) (k : ℕ) :
    ContDiff ℝ k (Top g u) ∧ ContDiff ℝ k (Vop g u) := by
  induction k with
  | zero =>
    constructor
    · exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
        (hasDerivAt_Top_Vop hu hg x).1.continuousAt)
    · exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
        (hasDerivAt_Top_Vop hu hg x).2.continuousAt)
  | succ k ih =>
    constructor
    · rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun x => (hasDerivAt_Top_Vop hu hg x).1.differentiableAt, by simp, ?_⟩
      have hEq : deriv (Top g u) = Vop g u := funext fun x => (hasDerivAt_Top_Vop hu hg x).1.deriv
      rw [hEq]
      exact ih.2
    · rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun x => (hasDerivAt_Top_Vop hu hg x).2.differentiableAt, by simp, ?_⟩
      have hEq : deriv (Vop g u) = fun x => u x - g ^ 2 * Top g u x :=
        funext fun x => (hasDerivAt_Top_Vop hu hg x).2.deriv
      rw [hEq]
      exact (hu.2.1 k).sub (contDiff_const.mul ih.1)

private lemma Top_nice {u : ℝ → ℝ} (hu : Nice u) {g : ℝ} (hg : 0 < g)
    (hF : Ffn u (Complex.I * g) = 0) : Nice (Top g u) :=
  ⟨Top_even hu hF, fun k => (Top_contDiff hu hg k).1, (Top_Vop_bounds hu hg hF).1⟩

private lemma ibp_real_complex {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hbd_f : ∃ C > 0, ∀ x, |f x| ≤ C * phi x)
    (hbd_f' : ∃ C > 0, ∀ x, |f' x| ≤ C * phi x)
    (hf'_cont : Continuous f') (s : ℂ) :
    (∫ x : ℝ, Complex.exp (s * x) * (f' x : ℂ)) = -s * ∫ x : ℝ, Complex.exp (s * x) * (f x : ℂ) := by
  obtain ⟨Cf, hCf, hfb⟩ := hbd_f
  obtain ⟨Cf', hCf', hf'b⟩ := hbd_f'
  obtain ⟨C0, hC0, hdec⟩ := phi_rapid_decay (|s.re| + 2)
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hcont_f : Continuous (fun x : ℝ => Complex.exp (s * x) * (f x : ℂ)) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp hf_cont)
  have hcont_f' : Continuous (fun x : ℝ => Complex.exp (s * x) * (f' x : ℂ)) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp hf'_cont)
  have hint_f : Integrable (fun x : ℝ => Complex.exp (s * x) * (f x : ℂ)) := by
    refine (integrable_exp_neg_abs'.const_mul (Cf * C0)).mono' hcont_f.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have hre : (s * (x : ℂ)).re = s.re * x := by simp
    rw [hre]
    have h1 : |f x| ≤ Cf * C0 * Real.exp (-(|s.re| + 2) * |x|) := by
      calc |f x| ≤ Cf * phi x := hfb x
        _ ≤ Cf * (C0 * Real.exp (-(|s.re| + 2) * |x|)) := mul_le_mul_of_nonneg_left (hdec x) hCf.le
        _ = Cf * C0 * Real.exp (-(|s.re| + 2) * |x|) := by ring
    have h2 : s.re * x ≤ |s.re| * |x| := (le_abs_self _).trans_eq (abs_mul _ _)
    calc
      Real.exp (s.re * x) * |f x|
        ≤ Real.exp (|s.re| * |x|) * (Cf * C0 * Real.exp (-(|s.re| + 2) * |x|)) := by gcongr
      _ = Cf * C0 * (Real.exp (|s.re| * |x|) * Real.exp (-(|s.re| + 2) * |x|)) := by ring
      _ = Cf * C0 * Real.exp (-2 * |x|) := by rw [← Real.exp_add]; congr 2; ring
      _ ≤ Cf * C0 * Real.exp (-|x|) := by gcongr; linarith [abs_nonneg x]
  have hint_f' : Integrable (fun x : ℝ => Complex.exp (s * x) * (f' x : ℂ)) := by
    refine (integrable_exp_neg_abs'.const_mul (Cf' * C0)).mono' hcont_f'.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have hre : (s * (x : ℂ)).re = s.re * x := by simp
    rw [hre]
    have h1 : |f' x| ≤ Cf' * C0 * Real.exp (-(|s.re| + 2) * |x|) := by
      calc |f' x| ≤ Cf' * phi x := hf'b x
        _ ≤ Cf' * (C0 * Real.exp (-(|s.re| + 2) * |x|)) := mul_le_mul_of_nonneg_left (hdec x) hCf'.le
        _ = Cf' * C0 * Real.exp (-(|s.re| + 2) * |x|) := by ring
    have h2 : s.re * x ≤ |s.re| * |x| := (le_abs_self _).trans_eq (abs_mul _ _)
    calc
      Real.exp (s.re * x) * |f' x|
        ≤ Real.exp (|s.re| * |x|) * (Cf' * C0 * Real.exp (-(|s.re| + 2) * |x|)) := by gcongr
      _ = Cf' * C0 * (Real.exp (|s.re| * |x|) * Real.exp (-(|s.re| + 2) * |x|)) := by ring
      _ = Cf' * C0 * Real.exp (-2 * |x|) := by rw [← Real.exp_add]; congr 2; ring
      _ ≤ Cf' * C0 * Real.exp (-|x|) := by gcongr; linarith [abs_nonneg x]
  have hibp_R : ∀ R : ℝ,
      (∫ x in (-R)..R, Complex.exp (s * x) * (f' x : ℂ)) +
      s * (∫ x in (-R)..R, Complex.exp (s * x) * (f x : ℂ)) =
      Complex.exp (s * R) * (f R : ℂ) - Complex.exp (s * (-R : ℝ)) * (f (-R) : ℂ) := by
    intro R
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => Complex.exp (s * x) * (f x : ℂ))
      (f' := fun x : ℝ => s * (Complex.exp (s * x) * (f x : ℂ)) + Complex.exp (s * x) * (f' x : ℂ))
      (a := -R) (b := R)
      (fun x _ => by
        have h1 : HasDerivAt (fun t : ℝ => Complex.exp (s * t)) (Complex.exp (s * x) * s) x := by
          have := ((hasDerivAt_id x).ofReal_comp.const_mul s).cexp
          convert this using 1; dsimp [id]; simp
        have h2 : HasDerivAt (fun t : ℝ => (f t : ℂ)) (f' x : ℂ) x := (hf x).ofReal_comp
        convert h1.fun_mul h2 using 1; ring)
      ((hint_f.const_mul s).add hint_f').intervalIntegrable
    rw [intervalIntegral.integral_add (hint_f.const_mul s).intervalIntegrable hint_f'.intervalIntegrable,
      intervalIntegral.integral_const_mul] at hFTC
    linear_combination hFTC
  have hlim_bd : Tendsto (fun R : ℝ => Complex.exp (s * R) * (f R : ℂ) -
      Complex.exp (s * (-R : ℝ)) * (f (-R) : ℂ)) atTop (𝓝 0) := by
    have hpos : Tendsto (fun R : ℝ => Complex.exp (s * R) * (f R : ℂ)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun R => Cf * C0 * Real.exp (-R)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
        rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
        have hre : (s * (R : ℂ)).re = s.re * R := by simp
        rw [hre]
        have h1 : |f R| ≤ Cf * C0 * Real.exp (-(|s.re| + 2) * R) := by
          calc |f R| ≤ Cf * phi R := hfb R
            _ ≤ Cf * (C0 * Real.exp (-(|s.re| + 2) * |R|)) := mul_le_mul_of_nonneg_left (hdec R) hCf.le
            _ = Cf * C0 * Real.exp (-(|s.re| + 2) * R) := by rw [abs_of_nonneg hR]; ring
        have h2 : s.re * R ≤ |s.re| * R := mul_le_mul_of_nonneg_right (le_abs_self _) hR
        calc
          Real.exp (s.re * R) * |f R|
            ≤ Real.exp (|s.re| * R) * (Cf * C0 * Real.exp (-(|s.re| + 2) * R)) := by gcongr
          _ = Cf * C0 * (Real.exp (|s.re| * R) * Real.exp (-(|s.re| + 2) * R)) := by ring
          _ = Cf * C0 * Real.exp (-2 * R) := by rw [← Real.exp_add]; congr 2; ring
          _ ≤ Cf * C0 * Real.exp (-R) := by gcongr; linarith
      · simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (Cf * C0))
    have hneg : Tendsto (fun R : ℝ => Complex.exp (s * (-R : ℝ)) * (f (-R) : ℂ)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun R => Cf * C0 * Real.exp (-R)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
        rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
        have hre : (s * ((-R : ℝ) : ℂ)).re = s.re * (-R) := by simp
        rw [hre]
        have h1 : |f (-R)| ≤ Cf * C0 * Real.exp (-(|s.re| + 2) * R) := by
          calc |f (-R)| ≤ Cf * phi (-R) := hfb (-R)
            _ ≤ Cf * (C0 * Real.exp (-(|s.re| + 2) * |-R|)) := mul_le_mul_of_nonneg_left (hdec (-R)) hCf.le
            _ = Cf * C0 * Real.exp (-(|s.re| + 2) * R) := by rw [abs_neg, abs_of_nonneg hR]; ring
        have h2 : s.re * (-R) ≤ |s.re| * R := by
          have : -s.re ≤ |s.re| := neg_le_abs s.re
          nlinarith
        calc
          Real.exp (s.re * (-R)) * |f (-R)|
            ≤ Real.exp (|s.re| * R) * (Cf * C0 * Real.exp (-(|s.re| + 2) * R)) := by gcongr
          _ = Cf * C0 * (Real.exp (|s.re| * R) * Real.exp (-(|s.re| + 2) * R)) := by ring
          _ = Cf * C0 * Real.exp (-2 * R) := by rw [← Real.exp_add]; congr 2; ring
          _ ≤ Cf * C0 * Real.exp (-R) := by gcongr; linarith
      · simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (Cf * C0))
    simpa using hpos.sub hneg
  have hlim_L : Tendsto (fun R : ℝ =>
      (∫ x in (-R)..R, Complex.exp (s * x) * (f' x : ℂ)) +
      s * (∫ x in (-R)..R, Complex.exp (s * x) * (f x : ℂ))) atTop
      (𝓝 ((∫ x : ℝ, Complex.exp (s * x) * (f' x : ℂ)) +
        s * (∫ x : ℝ, Complex.exp (s * x) * (f x : ℂ)))) := by
    have h1 := intervalIntegral_tendsto_integral hint_f' tendsto_neg_atTop_atBot tendsto_id
    have h2 := (intervalIntegral_tendsto_integral hint_f tendsto_neg_atTop_atBot tendsto_id).const_mul s
    exact h1.add h2
  have hlim_L' : Tendsto (fun R : ℝ =>
      (∫ x in (-R)..R, Complex.exp (s * x) * (f' x : ℂ)) +
      s * (∫ x in (-R)..R, Complex.exp (s * x) * (f x : ℂ))) atTop (𝓝 0) :=
    hlim_bd.congr fun R => (hibp_R R).symm
  have heq0 := tendsto_nhds_unique hlim_L hlim_L'
  linear_combination heq0

private lemma Ffn_Top_eq {u : ℝ → ℝ} (hu : Nice u) {g : ℝ} (hg : 0 < g)
    (hF : Ffn u (Complex.I * g) = 0) (s : ℂ) :
    (s ^ 2 + (g : ℂ) ^ 2) * Ffn (Top g u) s = Ffn u s := by
  obtain ⟨hbdT, hbdV⟩ := Top_Vop_bounds hu hg hF
  have ⟨_, hcd, Cu, hCu, hbdU⟩ := hu
  obtain ⟨CT, hCT, hTb⟩ := hbdT
  have hbdV' : ∃ C > 0, ∀ x, |u x - g ^ 2 * Top g u x| ≤ C * phi x := by
    refine ⟨Cu + g ^ 2 * CT, by positivity, fun x => ?_⟩
    calc
      |u x - g ^ 2 * Top g u x| ≤ |u x| + |g ^ 2 * Top g u x| := abs_sub _ _
      _ = |u x| + g ^ 2 * |Top g u x| := by rw [abs_mul, abs_of_pos (sq_pos_of_pos hg)]
      _ ≤ Cu * phi x + g ^ 2 * (CT * phi x) := add_le_add (hbdU x) (mul_le_mul_of_nonneg_left (hTb x) (sq_nonneg g))
      _ = (Cu + g ^ 2 * CT) * phi x := by ring
  have h1 := ibp_real_complex (fun x => (hasDerivAt_Top_Vop hu hg x).1)
    ⟨CT, hCT, hTb⟩ hbdV (Top_contDiff hu hg 0).2.continuous s
  have h2 := ibp_real_complex (fun x => (hasDerivAt_Top_Vop hu hg x).2)
    hbdV hbdV' ((hcd 0).continuous.sub ((Top_contDiff hu hg 0).1.continuous.const_mul _)) s
  have hintU := hu.integrable_J s 0
  have hintT := (Top_nice hu hg hF).integrable_J s 0
  have hsplit : (∫ x : ℝ, Complex.exp (s * x) * ((u x - g ^ 2 * Top g u x : ℝ) : ℂ)) =
      Ffn u s - (g : ℂ) ^ 2 * Ffn (Top g u) s := by
    have hEq : (fun x : ℝ => Complex.exp (s * x) * ((u x - g ^ 2 * Top g u x : ℝ) : ℂ)) =
        (fun x : ℝ => (x : ℂ) ^ 0 * Complex.exp (s * x) * (u x : ℂ) -
          (g : ℂ) ^ 2 * ((x : ℂ) ^ 0 * Complex.exp (s * x) * (Top g u x : ℂ))) := by
      funext x; push_cast; ring
    rw [hEq, integral_sub hintU (hintT.const_mul _), integral_const_mul]
    rfl
  rw [hsplit, h1] at h2
  have hFT : (∫ x : ℝ, Complex.exp (s * x) * (Top g u x : ℂ)) = Ffn (Top g u) s := by
    unfold Ffn Jfn; simp
  rw [hFT] at h2
  linear_combination -h2

private lemma analyticOrderAt_quad_factor {g g' : ℝ} (hg : 0 < g) (hg' : 0 < g') :
    analyticOrderAt (fun s : ℂ => s ^ 2 + (g : ℂ) ^ 2) (Complex.I * g') =
      if g' = g then 1 else 0 := by
  have han : AnalyticAt ℂ (fun s : ℂ => s ^ 2 + (g : ℂ) ^ 2) (Complex.I * g') :=
    (analyticAt_id.pow 2).add analyticAt_const
  split_ifs with hgg
  · subst hgg
    rw [← Nat.cast_one, han.analyticOrderAt_eq_natCast]
    refine ⟨fun s => s + Complex.I * g', analyticAt_id.add analyticAt_const, ?_, Eventually.of_forall fun s => ?_⟩
    · intro h
      have := congrArg Complex.im h
      simp at this
      linarith
    · simp only [pow_one, smul_eq_mul]
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (g' : ℂ) ^ 2 * hI
  · rw [han.analyticOrderAt_eq_zero]
    intro h
    have hre := congrArg Complex.re h
    simp [sq] at hre
    have hsq : g' ^ 2 = g ^ 2 := by nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h1
    · exact hgg h1
    · linarith

private lemma basisRaw_props (g : ℝ) (hg : 0 < g) (r : ℕ)
    (hr : r < analyticOrderNatAt riemannZeta (1 / 2 + Complex.I * g)) :
    Nice ((Top g)^[r] phi) ∧
    (∀ g' : ℝ, 0 < g' →
      analyticOrderAt (Ffn ((Top g)^[r] phi)) (Complex.I * g') =
        if g' = g then ((analyticOrderNatAt riemannZeta (1 / 2 + Complex.I * g) - r : ℕ) : ℕ∞)
        else analyticOrderAt riemannZeta (1 / 2 + Complex.I * g')) := by
  induction r with
  | zero =>
    refine ⟨phi_nice, fun g' hg' => ?_⟩
    simp only [Function.iterate_zero, id_eq, Nat.sub_zero]
    obtain ⟨heq, hnt⟩ := analyticOrderAt_Ffn_phi hg'
    split_ifs with hgg
    · rw [hgg] at heq hnt ⊢
      rw [heq]
      exact (ENat.coe_toNat hnt).symm
    · exact heq
  | succ r ih =>
    obtain ⟨hNice, hord⟩ := ih (Nat.lt_of_succ_lt hr)
    have hF0 : Ffn ((Top g)^[r] phi) (Complex.I * g) = 0 := by
      have ho := hord g hg
      simp only [↓reduceIte] at ho
      apply apply_eq_zero_of_analyticOrderAt_ne_zero
      rw [ho]
      have hpos : 0 < analyticOrderNatAt riemannZeta (1 / 2 + Complex.I * g) - r := by omega
      exact_mod_cast hpos.ne'
    have hiter : (Top g)^[r + 1] phi = Top g ((Top g)^[r] phi) := Function.iterate_succ_apply' _ _ _
    rw [hiter]
    have hNice' := Top_nice hNice hg hF0
    refine ⟨hNice', fun g' hg' => ?_⟩
    have hmul := fun s => Ffn_Top_eq hNice hg hF0 s
    have hEq : (fun s => (s ^ 2 + (g : ℂ) ^ 2) * Ffn (Top g ((Top g)^[r] phi)) s) =
        Ffn ((Top g)^[r] phi) := funext hmul
    have han1 : AnalyticAt ℂ (fun s : ℂ => s ^ 2 + (g : ℂ) ^ 2) (Complex.I * g') :=
      (analyticAt_id.pow 2).add analyticAt_const
    have han2 : AnalyticAt ℂ (Ffn (Top g ((Top g)^[r] phi))) (Complex.I * g') :=
      hNice'.analyticOnNhd_F _ (Set.mem_univ _)
    have hadd := analyticOrderAt_fun_mul han1 han2
    rw [hEq, hord g' hg', analyticOrderAt_quad_factor hg hg'] at hadd
    by_cases hgg : g' = g
    · simp only [hgg, ↓reduceIte] at hadd ⊢
      have h1 : (1 : ℕ∞) + analyticOrderAt (Ffn (Top g ((Top g)^[r] phi))) (Complex.I * g) =
          (1 : ℕ∞) + ((analyticOrderNatAt riemannZeta (1 / 2 + Complex.I * g) - (r + 1) : ℕ) : ℕ∞) := by
        rw [← hadd]
        have hnat : analyticOrderNatAt riemannZeta (1 / 2 + Complex.I * g) - r =
            1 + (analyticOrderNatAt riemannZeta (1 / 2 + Complex.I * g) - (r + 1)) := by omega
        rw [hnat, Nat.cast_add, Nat.cast_one]
      exact WithTop.add_left_cancel (ENat.coe_ne_top 1) h1
    · simp only [hgg, ↓reduceIte, zero_add] at hadd ⊢
      exact hadd.symm

/-! ### Part 4: Triangular linear solve and final theorem assembly -/

private noncomputable def basisAdj (g : ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  let u := (Top g)^[r] phi
  u x - ((Ffn u (1 / 2 : ℂ)).re / (Ffn phi (1 / 2 : ℂ)).re) * phi x

private lemma basisAdj_props {g : ℝ} (hg : 0 < g) (r : ℕ)
    (hr1 : 1 ≤ r) (hr : r < analyticOrderNatAt riemannZeta (1 / 2 + Complex.I * g)) :
    let w := basisAdj g r
    let mg := analyticOrderNatAt riemannZeta (1 / 2 + Complex.I * g)
    Nice w ∧
    Jfn w (1 / 2 : ℂ) 0 = 0 ∧
    Jfn w (-1 / 2 : ℂ) 0 = 0 ∧
    (∀ g' : ℝ, 0 < g' → riemannZeta (1 / 2 + Complex.I * g') = 0 →
      (∀ k : ℕ, k < analyticOrderNatAt riemannZeta (1 / 2 + Complex.I * g') →
        g' ≠ g → Complex.I ^ k * Jfn w (Complex.I * g') k = 0) ∧
      (∀ k : ℕ, k < mg - r → Complex.I ^ k * Jfn w (Complex.I * g) k = 0) ∧
      (Complex.I ^ (mg - r) * Jfn w (Complex.I * g) (mg - r)).re ≠ 0) := by
  obtain ⟨hNiceU, hordU⟩ := basisRaw_props g hg r hr
  let u := (Top g)^[r] phi
  let α : ℝ := (Ffn u (1 / 2 : ℂ)).re / (Ffn phi (1 / 2 : ℂ)).re
  let w := basisAdj g r
  have hw_def : ∀ x, w x = u x - α * phi x := fun _ => rfl
  have hNiceW : Nice w := by
    have ⟨hu_ev, hu_cd, Cu, hCu, hub⟩ := hNiceU
    refine ⟨fun x => by rw [hw_def (-x), hw_def x]; dsimp only [u]; rw [hu_ev x, phi_even x],
      fun k => (hu_cd k).sub (contDiff_const.mul (phi_contDiff k)),
      Cu + |α| + 1, by positivity, fun x => ?_⟩
    rw [hw_def]
    calc
      |u x - α * phi x| ≤ |u x| + |α * phi x| := abs_sub _ _
      _ = |u x| + |α| * phi x := by rw [abs_mul, abs_of_pos (phi_pos x)]
      _ ≤ Cu * phi x + |α| * phi x := by linarith [hub x]
      _ ≤ (Cu + |α| + 1) * phi x := by nlinarith [phi_pos x]
  have hJ_lin : ∀ (s : ℂ) (k : ℕ), Jfn w s k = Jfn u s k - (α : ℂ) * Jfn phi s k := by
    intro s k
    unfold Jfn
    have hEq : (fun x : ℝ => (x : ℂ) ^ k * Complex.exp (s * x) * (w x : ℂ)) =
        (fun x : ℝ => (x : ℂ) ^ k * Complex.exp (s * x) * (u x : ℂ) -
          (α : ℂ) * ((x : ℂ) ^ k * Complex.exp (s * x) * (phi x : ℂ))) := by
      funext x; rw [hw_def]; push_cast; ring
    rw [hEq, integral_sub (hNiceU.integrable_J s k) ((phi_nice.integrable_J s k).const_mul _),
      integral_const_mul]
  have hhalf : Jfn w (1 / 2 : ℂ) 0 = 0 := by
    rw [hJ_lin]
    have hphipos := Ffn_phi_half_pos
    have hcast_half : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
    have hu_im : (Ffn u (1 / 2 : ℂ)).im = 0 := by
      rw [← hcast_half]; exact hNiceU.Ffn_real_im_eq_zero (1 / 2)
    have hp_im : (Ffn phi (1 / 2 : ℂ)).im = 0 := by
      rw [← hcast_half]; exact phi_nice.Ffn_real_im_eq_zero (1 / 2)
    have h1 : Ffn u (1 / 2 : ℂ) = ((Ffn u (1 / 2 : ℂ)).re : ℂ) :=
      Complex.ext rfl (by simpa using hu_im)
    have h2 : Ffn phi (1 / 2 : ℂ) = ((Ffn phi (1 / 2 : ℂ)).re : ℂ) :=
      Complex.ext rfl (by simpa using hp_im)
    change Ffn u (1 / 2 : ℂ) - (α : ℂ) * Ffn phi (1 / 2 : ℂ) = 0
    rw [h1, h2, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    have hR : (Ffn u (1 / 2 : ℂ)).re - α * (Ffn phi (1 / 2 : ℂ)).re = 0 := by
      simp only [α]
      rw [div_mul_cancel₀ _ hphipos.ne', sub_self]
    rw [hR, Complex.ofReal_zero]
  have hnhalf : Jfn w (-1 / 2 : ℂ) 0 = 0 := by
    have hev : Jfn w (-1 / 2 : ℂ) 0 = Jfn w (1 / 2 : ℂ) 0 := by
      unfold Jfn
      rw [← integral_neg_arg (fun x : ℝ => (x : ℂ) ^ 0 * Complex.exp ((1 / 2 : ℂ) * (x : ℂ)) * (w x : ℂ))]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [hNiceW.1 x]
      simp only [pow_zero, one_mul, Complex.ofReal_neg]
      congr 2; ring
    rw [hev, hhalf]
  refine ⟨hNiceW, hhalf, hnhalf, fun g' hg' _ => ?_⟩
  have hphi_zero : ∀ (h : ℝ), 0 < h → ∀ k < analyticOrderNatAt riemannZeta (1 / 2 + Complex.I * h),
      Jfn phi (Complex.I * h) k = 0 := by
    intro h hh k hk
    obtain ⟨heq, hnt⟩ := analyticOrderAt_Ffn_phi hh
    have hle : (analyticOrderNatAt riemannZeta (1 / 2 + Complex.I * h) : ℕ∞) ≤
        analyticOrderAt (Ffn phi) (Complex.I * h) := by
      rw [heq]; exact (ENat.coe_toNat hnt).le
    have h0 := ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
      (phi_nice.analyticOnNhd_F _ (Set.mem_univ _))).mp hle) k hk
    rwa [phi_nice.iteratedDeriv_F k] at h0
  refine ⟨fun k hk hne => ?_, fun k hk => ?_, ?_⟩
  · rw [hJ_lin, hphi_zero g' hg' k hk, mul_zero, sub_zero]
    have ho := hordU g' hg'
    simp only [hne, ↓reduceIte] at ho
    obtain ⟨_, hnt⟩ := analyticOrderAt_Ffn_phi hg'
    have hle : (analyticOrderNatAt riemannZeta (1 / 2 + Complex.I * g') : ℕ∞) ≤
        analyticOrderAt (Ffn u) (Complex.I * g') := by
      rw [ho]; exact (ENat.coe_toNat hnt).le
    have h0 := ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
      (hNiceU.analyticOnNhd_F _ (Set.mem_univ _))).mp hle) k hk
    rw [hNiceU.iteratedDeriv_F k] at h0
    dsimp only at h0
    rw [h0, mul_zero]
  · have hlt : k < analyticOrderNatAt riemannZeta (1 / 2 + Complex.I * g) := by omega
    rw [hJ_lin, hphi_zero g hg k hlt, mul_zero, sub_zero]
    have ho := hordU g hg
    simp only [↓reduceIte] at ho
    have h0 := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
      (hNiceU.analyticOnNhd_F _ (Set.mem_univ _))).mp ho).1 k hk
    rw [hNiceU.iteratedDeriv_F k] at h0
    dsimp only at h0
    rw [h0, mul_zero]
  · set j := analyticOrderNatAt riemannZeta (1 / 2 + Complex.I * g) - r
    have hjlt : j < analyticOrderNatAt riemannZeta (1 / 2 + Complex.I * g) := by omega
    have hjet_eq : Complex.I ^ j * Jfn w (Complex.I * g) j = Complex.I ^ j * Jfn u (Complex.I * g) j := by
      rw [hJ_lin, hphi_zero g hg j hjlt, mul_zero, sub_zero]
    have hne : Complex.I ^ j * Jfn u (Complex.I * g) j ≠ 0 := by
      have ho := hordU g hg
      simp only [↓reduceIte] at ho
      have hnz := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
        (hNiceU.analyticOnNhd_F _ (Set.mem_univ _))).mp ho).2
      rw [hNiceU.iteratedDeriv_F j] at hnz
      dsimp only at hnz
      exact mul_ne_zero (pow_ne_zero j Complex.I_ne_zero) hnz
    rw [hjet_eq]
    intro hre0
    apply hne
    exact Complex.ext hre0 (hNiceU.jet_im_eq_zero g j)

private lemma triangular_solve (n : ℕ) (a : ℕ → ℕ → ℝ)
    (hdiag : ∀ j, 1 ≤ j → j < n → a j j ≠ 0)
    (hlow : ∀ j k, 1 ≤ j → j < n → 1 ≤ k → k < j → a j k = 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ b : ℕ → ℝ, ∀ δ : ℝ, 0 < δ → (∀ k, 1 ≤ k → k < n → |b k| < δ) →
      ∃ c : ℕ → ℝ,
        (∀ j, 1 ≤ j → j < n → |c j| ≤ M * δ) ∧
        (∀ k, 1 ≤ k → k < n → (∑ j ∈ Finset.Ico 1 n, c j * a j k) = b k) := by
  induction n with
  | zero => exact ⟨1, one_pos, fun _ _ _ _ => ⟨fun _ => 0, fun _ h1 h2 => by omega, fun _ h1 h2 => by omega⟩⟩
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      exact ⟨1, one_pos, fun _ _ _ _ => ⟨fun _ => 0, fun _ h1 h2 => by omega, fun _ h1 h2 => by omega⟩⟩
    obtain ⟨M₀, hM₀, hsol₀⟩ := ih
      (fun j hj1 hjm => hdiag j hj1 (by omega))
      (fun j k hj1 hjm hk1 hkj => hlow j k hj1 (by omega) hk1 hkj)
    let S_a : ℝ := ∑ j ∈ Finset.Ico 1 m, |a j m|
    have hdm : a m m ≠ 0 := hdiag m (by omega) (Nat.lt_succ_self m)
    let M : ℝ := max M₀ ((1 + M₀ * S_a) / |a m m|)
    refine ⟨M, lt_of_lt_of_le hM₀ (le_max_left _ _), fun b δ hδ hb => ?_⟩
    obtain ⟨c₀, hc₀_bd, hc₀_eq⟩ := hsol₀ b δ hδ (fun k hk1 hkm => hb k hk1 (by omega))
    let cm : ℝ := (b m - ∑ j ∈ Finset.Ico 1 m, c₀ j * a j m) / a m m
    let c : ℕ → ℝ := fun j => if j = m then cm else c₀ j
    refine ⟨c, fun j hj1 hjm => ?_, fun k hk1 hkm => ?_⟩
    · by_cases hje : j = m
      · rw [hje]
        simp only [c, ↓reduceIte, cm, abs_div]
        have hsum_le : |∑ i ∈ Finset.Ico 1 m, c₀ i * a i m| ≤ M₀ * S_a * δ := by
          calc
            |∑ i ∈ Finset.Ico 1 m, c₀ i * a i m|
              ≤ ∑ i ∈ Finset.Ico 1 m, |c₀ i * a i m| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i ∈ Finset.Ico 1 m, (M₀ * δ) * |a i m| := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hc₀_bd i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2) (abs_nonneg _)
            _ = M₀ * S_a * δ := by rw [← Finset.mul_sum]; simp only [S_a]; ring
        have hbm : |b m| ≤ δ := (hb m (by omega) (Nat.lt_succ_self m)).le
        have hnum : |b m - ∑ i ∈ Finset.Ico 1 m, c₀ i * a i m| ≤ (1 + M₀ * S_a) * δ := by
          calc
            _ ≤ |b m| + |∑ i ∈ Finset.Ico 1 m, c₀ i * a i m| := abs_sub _ _
            _ ≤ δ + M₀ * S_a * δ := add_le_add hbm hsum_le
            _ = (1 + M₀ * S_a) * δ := by ring
        calc
          |b m - ∑ i ∈ Finset.Ico 1 m, c₀ i * a i m| / |a m m|
            ≤ ((1 + M₀ * S_a) * δ) / |a m m| := div_le_div_of_nonneg_right hnum (abs_nonneg _)
          _ = ((1 + M₀ * S_a) / |a m m|) * δ := by ring
          _ ≤ M * δ := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le
      · simp only [c, hje, ↓reduceIte]
        exact (hc₀_bd j hj1 (by omega)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le)
    · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m)]
      have hprev : ∑ j ∈ Finset.Ico 1 m, c j * a j k = ∑ j ∈ Finset.Ico 1 m, c₀ j * a j k := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ m := (Finset.mem_Ico.mp hj).2.ne
        simp [c, hne]
      rw [hprev]
      by_cases hke : k = m
      · rw [hke]
        simp only [c, ↓reduceIte, cm]
        rw [div_mul_cancel₀ _ hdm]
        ring
      · simp only [c, ↓reduceIte]
        rw [hlow m k (by omega) (Nat.lt_succ_self m) hk1 (by omega), mul_zero, add_zero]
        exact hc₀_eq k hk1 (by omega)

private noncomputable def zPt (g : ℝ) : ℂ := (1 / 2 : ℂ) + Complex.I * g

private def GammaSet (g : ℝ) : Prop := 0 < g ∧ riemannZeta (zPt g) = 0

private noncomputable def multZ (g : ℝ) : ℕ := analyticOrderNatAt riemannZeta (zPt g)

private lemma multZ_eq (g : ℝ) : multZ g = analyticOrderNatAt riemannZeta (1 / 2 + Complex.I * g) := rfl

private lemma integrable_sum' {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    (hF : ∀ i ∈ s, Integrable (F i)) :
    Integrable (fun x : ℝ => ∑ i ∈ s, F i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (integrable_zero ℝ ℂ volume)
  | @insert a t ha ih =>
    have hEq : (fun x : ℝ => ∑ i ∈ insert a t, F i x) = fun x => F a x + ∑ i ∈ t, F i x := by
      funext x; exact Finset.sum_insert ha
    rw [hEq]
    exact (hF a (Finset.mem_insert_self a t)).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private lemma integral_sum' {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    (hF : ∀ i ∈ s, Integrable (F i)) :
    (∫ x : ℝ, ∑ i ∈ s, F i x) = ∑ i ∈ s, ∫ x : ℝ, F i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hEq : (fun x : ℝ => ∑ i ∈ insert a t, F i x) = fun x => F a x + ∑ i ∈ t, F i x := by
      funext x; exact Finset.sum_insert ha
    rw [hEq, integral_add (hF a (Finset.mem_insert_self a t))
      (integrable_sum' t F fun i hi => hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private noncomputable def jetFn (f : ℝ → ℝ) (g : ℝ) (k : ℕ) : ℂ :=
  Complex.I ^ k * Jfn f (Complex.I * g) k

private def okCond (η : ℝ) (f : ℝ → ℝ) : Prop :=
  isEven f ∧ (∀ k : ℕ, ContDiff ℝ k f) ∧
  (∀ x, (1 - η) * phi x ≤ f x ∧ f x ≤ (1 + η) * phi x) ∧
  Jfn f (1 / 2) 0 = Jfn phi (1 / 2) 0 ∧ Jfn f (-1 / 2) 0 = Jfn phi (-1 / 2) 0 ∧
  (∀ g, GammaSet g → jetFn f g 0 = 0)

private lemma multZ_pos {g : ℝ} (hg : GammaSet g) : 0 < multZ g := by
  obtain ⟨_, hnt⟩ := analyticOrderAt_Ffn_phi hg.1
  have han : AnalyticAt ℂ riemannZeta (zPt g) :=
    analyticOn_riemannZeta _ (by intro h; have := congrArg Complex.re h; simp [zPt] at this)
  have hne0 : analyticOrderAt riemannZeta (zPt g) ≠ 0 := han.analyticOrderAt_ne_zero.mpr hg.2
  have hval : ((multZ g : ℕ) : ℕ∞) = analyticOrderAt riemannZeta (zPt g) := ENat.coe_toNat hnt
  by_contra h0
  have hm0 : multZ g = 0 := by omega
  rw [hm0, Nat.cast_zero] at hval
  exact hne0 hval.symm

private lemma phi_jet_zero {g : ℝ} (hg : GammaSet g) {k : ℕ} (hk : k < multZ g) :
    jetFn phi g k = 0 := by
  obtain ⟨heq, hnt⟩ := analyticOrderAt_Ffn_phi hg.1
  have hle : (multZ g : ℕ∞) ≤ analyticOrderAt (Ffn phi) (Complex.I * g) := by
    rw [heq]; exact (ENat.coe_toNat hnt).le
  have h0 := ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    (phi_nice.analyticOnNhd_F _ (Set.mem_univ _))).mp hle) k hk
  rw [phi_nice.iteratedDeriv_F k] at h0
  dsimp only at h0
  unfold jetFn
  rw [h0, mul_zero]

private lemma Jfn_perturb {S : Finset ℝ} {c : ℝ → ℕ → ℝ} {w : ℝ → ℕ → ℝ → ℝ}
    (hw_nice : ∀ g ∈ S, ∀ j ∈ Finset.Ico 1 (multZ g), Nice (w g j)) (s : ℂ) (k : ℕ) :
    Jfn (fun x => phi x + ∑ g ∈ S, ∑ j ∈ Finset.Ico 1 (multZ g), c g j * w g j x) s k =
      Jfn phi s k + ∑ g ∈ S, ∑ j ∈ Finset.Ico 1 (multZ g), (c g j : ℂ) * Jfn (w g j) s k := by
  unfold Jfn
  have hEq : (fun x : ℝ => (x : ℂ) ^ k * Complex.exp (s * x) *
        ((phi x + ∑ g ∈ S, ∑ j ∈ Finset.Ico 1 (multZ g), c g j * w g j x : ℝ) : ℂ)) =
      (fun x : ℝ => (x : ℂ) ^ k * Complex.exp (s * x) * (phi x : ℂ) +
        ∑ g ∈ S, ∑ j ∈ Finset.Ico 1 (multZ g),
          (c g j : ℂ) * ((x : ℂ) ^ k * Complex.exp (s * x) * (w g j x : ℂ))) := by
    funext x
    simp only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hEq]
  have hint_sum : Integrable (fun x : ℝ => ∑ g ∈ S, ∑ j ∈ Finset.Ico 1 (multZ g),
      (c g j : ℂ) * ((x : ℂ) ^ k * Complex.exp (s * x) * (w g j x : ℂ))) :=
    integrable_sum' S _ fun g hg => integrable_sum' _ _ fun j hj =>
      ((hw_nice g hg j hj).integrable_J s k).const_mul _
  rw [integral_add (phi_nice.integrable_J s k) hint_sum,
    integral_sum' S _ (fun g hg => integrable_sum' _ _ fun j hj =>
      ((hw_nice g hg j hj).integrable_J s k).const_mul _)]
  rw [add_right_inj]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [integral_sum' _ _ (fun j hj => ((hw_nice g hg j hj).integrable_J s k).const_mul _)]
  refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _

private lemma main_part1 {η : ℝ} (hη0 : 0 < η) (S : Finset ℝ) (hS : ∀ g ∈ S, GammaSet g) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b : ℝ → ℕ → ℝ,
      (∀ g ∈ S, ∀ k : ℕ, 1 ≤ k → k < multZ g → |b g k| < δ) →
      ∃ f, okCond η f ∧ ∀ g, GammaSet g → ∀ k : ℕ, 1 ≤ k → k < multZ g →
        jetFn f g k = if g ∈ S then (b g k : ℂ) else 0 := by
  let w : ℝ → ℕ → ℝ → ℝ := fun g j => basisAdj g (multZ g - j)
  let aMat : ℝ → ℕ → ℕ → ℝ := fun g j k => (jetFn (w g j) g k).re
  have hw_nice : ∀ g ∈ S, ∀ j ∈ Finset.Ico 1 (multZ g), Nice (w g j) := by
    intro g hg j hj
    have hj1 := (Finset.mem_Ico.mp hj).1
    have hjm := (Finset.mem_Ico.mp hj).2
    exact (basisAdj_props (hS g hg).1 (multZ g - j) (by omega) (by rw [← multZ_eq g]; omega)).1
  have hCw_ex : ∀ g ∈ S, ∀ j ∈ Finset.Ico 1 (multZ g),
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |w g j x| ≤ C * phi x :=
    fun g hg j hj => (hw_nice g hg j hj).2.2
  let Cw : ℝ → ℕ → ℝ := fun g j =>
    if h : g ∈ S ∧ j ∈ Finset.Ico 1 (multZ g) then (hCw_ex g h.1 j h.2).choose else 1
  have hCw_pos : ∀ g j, 0 < Cw g j := by
    intro g j; unfold Cw; split_ifs with h
    · exact (hCw_ex g h.1 j h.2).choose_spec.1
    · exact one_pos
  have hCw_bd : ∀ g ∈ S, ∀ j ∈ Finset.Ico 1 (multZ g), ∀ x : ℝ, |w g j x| ≤ Cw g j * phi x := by
    intro g hg j hj x
    simp only [Cw, hg, hj, and_self, ↓reduceDIte]
    exact (hCw_ex g hg j hj).choose_spec.2 x
  have hM_ex : ∀ g ∈ S, ∃ M : ℝ, 0 < M ∧ ∀ b : ℕ → ℝ, ∀ δ : ℝ, 0 < δ →
      (∀ k, 1 ≤ k → k < multZ g → |b k| < δ) →
      ∃ c : ℕ → ℝ,
        (∀ j, 1 ≤ j → j < multZ g → |c j| ≤ M * δ) ∧
        (∀ k, 1 ≤ k → k < multZ g → (∑ j ∈ Finset.Ico 1 (multZ g), c j * aMat g j k) = b k) := by
    intro g hg
    refine triangular_solve (multZ g) (aMat g) ?_ ?_
    · intro j hj1 hjm
      have hbp := basisAdj_props (hS g hg).1 (multZ g - j) (by omega) (by rw [← multZ_eq g]; omega)
      have hsub : analyticOrderNatAt riemannZeta (1 / 2 + Complex.I * g) - (multZ g - j) = j := by
        rw [← multZ_eq g]; omega
      have hnz := (hbp.2.2.2 g (hS g hg).1 (hS g hg).2).2.2
      rw [hsub] at hnz
      exact hnz
    · intro j k hj1 hjm hk1 hkj
      have hbp := basisAdj_props (hS g hg).1 (multZ g - j) (by omega) (by rw [← multZ_eq g]; omega)
      have h0 := (hbp.2.2.2 g (hS g hg).1 (hS g hg).2).2.1 k (by rw [← multZ_eq g]; omega)
      change (Complex.I ^ k * Jfn (basisAdj g (multZ g - j)) (Complex.I * g) k).re = 0
      rw [h0, Complex.zero_re]
  let Mg : ℝ → ℝ := fun g => if h : g ∈ S then (hM_ex g h).choose else 1
  have hMg_pos : ∀ g, 0 < Mg g := by
    intro g; unfold Mg; split_ifs with h
    · exact (hM_ex g h).choose_spec.1
    · exact one_pos
  let Wtot : ℝ := ∑ g ∈ S, Mg g * ∑ j ∈ Finset.Ico 1 (multZ g), Cw g j
  have hWtot_nn : 0 ≤ Wtot := Finset.sum_nonneg fun g _ =>
    mul_nonneg (hMg_pos g).le (Finset.sum_nonneg fun j _ => (hCw_pos g j).le)
  let δ : ℝ := η / (Wtot + 1)
  have hδ : 0 < δ := div_pos hη0 (by linarith)
  refine ⟨δ, hδ, fun b hb => ?_⟩
  have hc_ex : ∀ g ∈ S, ∃ c : ℕ → ℝ,
      (∀ j, 1 ≤ j → j < multZ g → |c j| ≤ Mg g * δ) ∧
      (∀ k, 1 ≤ k → k < multZ g → (∑ j ∈ Finset.Ico 1 (multZ g), c j * aMat g j k) = b g k) := by
    intro g hg
    have hspec := (hM_ex g hg).choose_spec.2 (b g) δ hδ (fun k hk1 hkm => hb g hg k hk1 hkm)
    simpa only [Mg, hg, ↓reduceDIte] using hspec
  let c : ℝ → ℕ → ℝ := fun g j => if h : g ∈ S then (hc_ex g h).choose j else 0
  have hc_bd : ∀ g ∈ S, ∀ j ∈ Finset.Ico 1 (multZ g), |c g j| ≤ Mg g * δ := by
    intro g hg j hj
    simp only [c, hg, ↓reduceDIte]
    exact (hc_ex g hg).choose_spec.1 j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
  have hc_eq : ∀ g ∈ S, ∀ k, 1 ≤ k → k < multZ g →
      (∑ j ∈ Finset.Ico 1 (multZ g), c g j * aMat g j k) = b g k := by
    intro g hg k hk1 hkm
    simp only [c, hg, ↓reduceDIte]
    exact (hc_ex g hg).choose_spec.2 k hk1 hkm
  let f : ℝ → ℝ := fun x => phi x + ∑ g ∈ S, ∑ j ∈ Finset.Ico 1 (multZ g), c g j * w g j x
  have hJ_f : ∀ (s : ℂ) (k : ℕ), Jfn f s k =
      Jfn phi s k + ∑ g ∈ S, ∑ j ∈ Finset.Ico 1 (multZ g), (c g j : ℂ) * Jfn (w g j) s k :=
    fun s k => Jfn_perturb hw_nice s k
  refine ⟨f, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    dsimp only [f]
    rw [phi_even x, add_right_inj]
    refine Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun j hj => ?_
    rw [(hw_nice g hg j hj).1 x]
  · intro k
    refine (phi_contDiff k).add ?_
    refine ContDiff.sum fun g hg => ContDiff.sum fun j hj => ?_
    exact contDiff_const.mul ((hw_nice g hg j hj).2.1 k)
  · intro x
    have hdiff : |∑ g ∈ S, ∑ j ∈ Finset.Ico 1 (multZ g), c g j * w g j x| ≤ η * phi x := by
      calc
        |∑ g ∈ S, ∑ j ∈ Finset.Ico 1 (multZ g), c g j * w g j x|
          ≤ ∑ g ∈ S, |∑ j ∈ Finset.Ico 1 (multZ g), c g j * w g j x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ g ∈ S, ∑ j ∈ Finset.Ico 1 (multZ g), |c g j * w g j x| :=
          Finset.sum_le_sum fun g _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ g ∈ S, ∑ j ∈ Finset.Ico 1 (multZ g), (Mg g * δ) * (Cw g j * phi x) := by
          refine Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun j hj => ?_
          rw [abs_mul]
          exact mul_le_mul (hc_bd g hg j hj) (hCw_bd g hg j hj x) (abs_nonneg _)
            (mul_nonneg (hMg_pos g).le hδ.le)
        _ = Wtot * δ * phi x := by
          simp only [Wtot]
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ η * phi x := by
          have hWle : Wtot * δ ≤ η := by
            simp only [δ]
            rw [mul_div_assoc', div_le_iff₀ (by linarith)]
            nlinarith
          exact mul_le_mul_of_nonneg_right hWle (phi_pos x).le
    have habs := abs_le.mp hdiff
    dsimp only [f]
    constructor <;> linarith
  · rw [hJ_f]
    have hsum0 : ∑ g ∈ S, ∑ j ∈ Finset.Ico 1 (multZ g), (c g j : ℂ) * Jfn (w g j) (1 / 2) 0 = 0 := by
      refine Finset.sum_eq_zero fun g hg => Finset.sum_eq_zero fun j hj => ?_
      have hj1 := (Finset.mem_Ico.mp hj).1
      have hjm := (Finset.mem_Ico.mp hj).2
      have hbp := basisAdj_props (hS g hg).1 (multZ g - j) (by omega) (by rw [← multZ_eq g]; omega)
      rw [hbp.2.1, mul_zero]
    rw [hsum0, add_zero]
  · rw [hJ_f]
    have hsum0 : ∑ g ∈ S, ∑ j ∈ Finset.Ico 1 (multZ g), (c g j : ℂ) * Jfn (w g j) (-1 / 2) 0 = 0 := by
      refine Finset.sum_eq_zero fun g hg => Finset.sum_eq_zero fun j hj => ?_
      have hj1 := (Finset.mem_Ico.mp hj).1
      have hjm := (Finset.mem_Ico.mp hj).2
      have hbp := basisAdj_props (hS g hg).1 (multZ g - j) (by omega) (by rw [← multZ_eq g]; omega)
      rw [hbp.2.2.1, mul_zero]
    rw [hsum0, add_zero]
  · intro g hg
    have hjf : jetFn f g 0 = jetFn phi g 0 +
        ∑ g' ∈ S, ∑ j ∈ Finset.Ico 1 (multZ g'), (c g' j : ℂ) * jetFn (w g' j) g 0 := by
      unfold jetFn
      rw [hJ_f, pow_zero, one_mul]
      simp only [pow_zero, one_mul]
    rw [hjf, phi_jet_zero hg (multZ_pos hg), zero_add]
    refine Finset.sum_eq_zero fun g' hg' => Finset.sum_eq_zero fun j hj => ?_
    have hj1 := (Finset.mem_Ico.mp hj).1
    have hjm := (Finset.mem_Ico.mp hj).2
    have hbp := basisAdj_props (hS g' hg').1 (multZ g' - j) (by omega) (by rw [← multZ_eq g']; omega)
    by_cases hgg : g = g'
    · subst hgg
      have h0 := (hbp.2.2.2 g hg.1 hg.2).2.1 0 (by rw [← multZ_eq g]; omega)
      change (c g j : ℂ) * (Complex.I ^ 0 * Jfn (w g j) (Complex.I * g) 0) = 0
      rw [h0, mul_zero]
    · have h0 := (hbp.2.2.2 g hg.1 hg.2).1 0 (by rw [← multZ_eq g]; exact multZ_pos hg) hgg
      change (c g' j : ℂ) * (Complex.I ^ 0 * Jfn (w g' j) (Complex.I * g) 0) = 0
      rw [h0, mul_zero]
  · intro g hg k hk1 hkm
    have hjf : jetFn f g k = jetFn phi g k +
        ∑ g' ∈ S, ∑ j ∈ Finset.Ico 1 (multZ g'), (c g' j : ℂ) * jetFn (w g' j) g k := by
      unfold jetFn
      rw [hJ_f, mul_add, Finset.mul_sum]
      rw [add_right_inj]
      refine Finset.sum_congr rfl fun g' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hjf, phi_jet_zero hg hkm, zero_add]
    split_ifs with hgS
    · rw [Finset.sum_eq_single g]
      · have hreal : ∀ j ∈ Finset.Ico 1 (multZ g), jetFn (w g j) g k = (aMat g j k : ℂ) := by
          intro j hj
          apply Complex.ext
          · rfl
          · exact (hw_nice g hgS j hj).jet_im_eq_zero g k
        calc
          ∑ j ∈ Finset.Ico 1 (multZ g), (c g j : ℂ) * jetFn (w g j) g k
            = ∑ j ∈ Finset.Ico 1 (multZ g), ((c g j * aMat g j k : ℝ) : ℂ) := by
              refine Finset.sum_congr rfl fun j hj => by rw [hreal j hj]; push_cast; rfl
          _ = ((∑ j ∈ Finset.Ico 1 (multZ g), c g j * aMat g j k : ℝ) : ℂ) := by rw [Complex.ofReal_sum]
          _ = (b g k : ℂ) := by rw [hc_eq g hgS k hk1 hkm]
      · intro g' hg' hne
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj1 := (Finset.mem_Ico.mp hj).1
        have hjm := (Finset.mem_Ico.mp hj).2
        have hbp := basisAdj_props (hS g' hg').1 (multZ g' - j) (by omega) (by rw [← multZ_eq g']; omega)
        have h0 := (hbp.2.2.2 g hg.1 hg.2).1 k (by rw [← multZ_eq g]; exact hkm) (Ne.symm hne)
        change (c g' j : ℂ) * (Complex.I ^ k * Jfn (w g' j) (Complex.I * g) k) = 0
        rw [h0, mul_zero]
      · intro hnot; exact False.elim (hnot hgS)
    · refine Finset.sum_eq_zero fun g' hg' => Finset.sum_eq_zero fun j hj => ?_
      have hj1 := (Finset.mem_Ico.mp hj).1
      have hjm := (Finset.mem_Ico.mp hj).2
      have hbp := basisAdj_props (hS g' hg').1 (multZ g' - j) (by omega) (by rw [← multZ_eq g']; omega)
      have hne : g ≠ g' := fun h => hgS (h ▸ hg')
      have h0 := (hbp.2.2.2 g hg.1 hg.2).1 k (by rw [← multZ_eq g]; exact hkm) hne
      change (c g' j : ℂ) * (Complex.I ^ k * Jfn (w g' j) (Complex.I * g) k) = 0
      rw [h0, mul_zero]

private lemma main_part2 {η : ℝ} (hη0 : 0 < η) :
    (∀ f, okCond η f → ∀ g, GammaSet g → ∀ k : ℕ, k < multZ g → jetFn f g k = 0) ↔
      ∀ g, GammaSet g → multZ g = 1 := by
  constructor
  · intro hall g hg
    have hmg_pos := multZ_pos hg
    by_contra hne1
    have h2 : 2 ≤ multZ g := by omega
    obtain ⟨δ, hδ, hbuild⟩ := main_part1 hη0 {g} (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hg)
    let b : ℝ → ℕ → ℝ := fun _ _ => δ / 2
    obtain ⟨f, hok, hjet⟩ := hbuild b (fun _ _ _ _ _ => by simp only [b, abs_of_pos (half_pos hδ)]; linarith)
    have h1 := hjet g hg 1 le_rfl (by omega)
    simp only [Finset.mem_singleton, ↓reduceIte, b] at h1
    have h0 := hall f hok g hg 1 (by omega)
    rw [h0] at h1
    have hre := congrArg Complex.re h1
    simp at hre
    linarith
  · intro hsimple f hok g hg k hk
    have hm1 := hsimple g hg
    have hk0 : k = 0 := by omega
    subst hk0
    exact hok.2.2.2.2.2 g hg

end Bk01Proof

theorem Conjectures.TriangleLogSaving.Bk01 : (open scoped Classical in
open MeasureTheory in
let φ := fun x : ℝ => ∑' n : ℕ,
 let u := Real.pi * ((n:ℝ)+1)^2 * Real.exp (2*x)
 (4*u^2 - 6*u) * Real.exp (x/2-u)
let J := fun (f : ℝ → ℝ) (s : ℂ) (k : ℕ) =>
 ∫ x : ℝ, (x:ℂ)^k * Complex.exp (s*x) * f x
let even := fun f : ℝ → ℝ => ∀ x : ℝ, f (-x) = f x
RiemannHypothesis →
let z := fun g : ℝ => (1/2:ℂ) + Complex.I * g
let Γ := fun g : ℝ => 0 < g ∧ riemannZeta (z g) = 0
let m := fun g => analyticOrderNatAt riemannZeta (z g)
let jet := fun (f : ℝ → ℝ) (g : ℝ) (k : ℕ) =>
 Complex.I^k * J f (Complex.I*g) k
let ok := fun (η : ℝ) (f : ℝ → ℝ) =>
 even f ∧ (∀ k : ℕ, ContDiff ℝ k f) ∧
 (∀ x, (1-η)*φ x ≤ f x ∧ f x ≤ (1+η)*φ x) ∧
 J f (1/2) 0 = J φ (1/2) 0 ∧ J f (-1/2) 0 = J φ (-1/2) 0 ∧
 (∀ g, Γ g → jet f g 0 = 0)
∀ η : ℝ, 0 < η → η < 1 →
 (∀ S : Finset ℝ, (∀ g ∈ S, Γ g) →
  ∃ δ : ℝ, 0 < δ ∧ ∀ b : ℝ → ℕ → ℝ,
   (∀ g ∈ S, ∀ k : ℕ, 1 ≤ k → k < m g → |b g k| < δ) →
   ∃ f, ok η f ∧ ∀ g, Γ g → ∀ k : ℕ, 1 ≤ k → k < m g →
    jet f g k = if g ∈ S then (b g k : ℂ) else 0) ∧
 ((∀ f, ok η f → ∀ g, Γ g → ∀ k : ℕ, k < m g → jet f g k = 0) ↔
   ∀ g, Γ g → m g = 1)) := by
  intro φ J even _hRH z Γ m jet ok η hη0 _hη1
  exact ⟨Bk01Proof.main_part1 hη0, Bk01Proof.main_part2 hη0⟩
