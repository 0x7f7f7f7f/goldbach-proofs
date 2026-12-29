import Conjectures.TriangleLogSaving.Wp01.IdentityPole

noncomputable section
open MeasureTheory Filter
open scoped Real Topology ArithmeticFunction.vonMangoldt

namespace StepZ

private def part (L w : ℝ) (n : ℕ) (u : ℝ) : ℂ :=
  (Real.exp (u/2) : ℂ) * (ph (w*(L+u)) * raw (L+u) w n)

private def back (L h w : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  (Set.Ioc (0:ℝ) h).indicator (part L w n) (Real.log n - t)

private lemma int_series {μ : Measure ℝ} {F : ℕ → ℝ → ℂ}
    (hi : ∀ n, Integrable (F n) μ)
    (hs : Summable fun n => ∫ t, ‖F n t‖ ∂μ) :
    Integrable (fun t => ∑' n, F n t) μ := by
  refine ⟨AEStronglyMeasurable.tsum fun n => (hi n).1, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  refine lt_of_le_of_lt (lintegral_mono (fun _ => eNorm_tsum_le_tsum_eNorm)) ?_
  rw [lintegral_tsum (fun n => (hi n).1.eNorm)]
  simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (fun t => norm_nonneg _)) hs]
  exact ENNReal.ofReal_lt_top

private lemma part_int (L h w : ℝ) (n : ℕ) :
    IntegrableOn (part L w n) (Set.Ioc 0 h) := by
  apply Continuous.integrableOn_Ioc
  unfold part ph raw
  unfold ph
  fun_prop

-- The logarithm bound and summable majorant follow CGandGameEngineLearner's
-- Pc04.MontgomeryUpper coefficient argument, here for the uncorrected kernel.
private lemma part_bound (L h w : ℝ) (n : ℕ) {u : ℝ} (hu : u ≤ h) :
    ‖part L w n u‖ ≤ (Real.exp (h/2) * (2 * Real.exp (2*(L+h)))) * (1/(n:ℝ)^2) := by
  by_cases hz : n = 0
  · simp [part, raw, hz]
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hs := Real.sqrt_pos.mpr hn
  have hl : Λ n ≤ 2 * Real.sqrt n := by
    apply ArithmeticFunction.vonMangoldt_le_log.trans
    have h1 := Real.log_le_sub_one_of_pos hs
    rw [Real.log_sqrt hn.le] at h1
    linarith
  have he : Real.exp (-2 * |Real.log n - (L+u)|) ≤
      Real.exp (2*(L+h)) * (1/(n:ℝ)^2) := by
    have e : Real.exp (-2 * Real.log n) = 1/(n:ℝ)^2 := by
      rw [show -2 * Real.log n = -((2:ℕ) * Real.log n) by push_cast; ring,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn, one_div]
    rw [← e, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [le_abs_self (Real.log n - (L+u))]
  simp only [part, raw, ph, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _), one_mul, mul_one]
  rw [mul_assoc (Real.exp (h/2))]
  refine mul_le_mul (Real.exp_le_exp.mpr (by linarith)) ?_ ?_ (by positivity)
  · calc
      _ ≤ 2 * Real.sqrt n * (Real.exp (2*(L+h)) * (1/(n:ℝ)^2)) / Real.sqrt n :=
        div_le_div_of_nonneg_right (mul_le_mul hl he (by positivity) (by positivity)) hs.le
      _ = _ := by field_simp
  · exact div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (Real.exp_pos _).le) hs.le

private lemma part_sum (L h w : ℝ) :
    Summable fun n => ∫ u in Set.Ioc 0 h, ‖part L w n u‖ := by
  have hd := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left
    (Real.exp (h/2) * (2 * Real.exp (2*(L+h))))
  refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun u => norm_nonneg _) (fun n => ?_)
    (hd.mul_left (volume.real (Set.Ioc (0:ℝ) h)))
  rw [← smul_eq_mul, ← setIntegral_const]
  exact setIntegral_mono_on (part_int L h w n).norm (integrableOn_const (by simp))
    measurableSet_Ioc (fun u hu => part_bound L h w n hu.2)

private lemma reflected (L h w : ℝ) :
    IntegrableOn (fun u => ∑' n, part L w n u) (Set.Ioc 0 h) ∧
    Integrable (fun t => ∑' n, back L h w n t) ∧
    (∫ u in Set.Ioc 0 h, ∑' n, part L w n u) = ∫ t, ∑' n, back L h w n t := by
  have hi : ∀ n, Integrable (back L h w n) := by
    intro n
    exact (volume.measurePreserving_sub_left (Real.log n)).integrable_comp_of_integrable
      ((integrable_indicator_iff measurableSet_Ioc).mpr (part_int L h w n))
  have hs : Summable fun n => ∫ t, ‖back L h w n t‖ := by
    refine (part_sum L h w).congr (fun n => ?_)
    unfold back
    simp_rw [norm_indicator_eq_indicator_norm]
    rw [(volume.measurePreserving_sub_left (Real.log n)).integral_comp
      (Homeomorph.subLeft (Real.log n)).measurableEmbedding, integral_indicator measurableSet_Ioc]
  refine ⟨int_series (part_int L h w) (part_sum L h w), int_series hi hs, ?_⟩
  rw [← integral_tsum_of_summable_integral_norm hi hs,
    ← integral_tsum_of_summable_integral_norm (part_int L h w) (part_sum L h w)]
  refine tsum_congr fun n => ?_
  unfold back
  rw [(volume.measurePreserving_sub_left (Real.log n)).integral_comp
    (Homeomorph.subLeft (Real.log n)).measurableEmbedding, integral_indicator measurableSet_Ioc]

private lemma phase_mul (x y : ℝ) : ph x * ph y = ph (x+y) := by
  unfold ph
  rw [← Complex.exp_add, Complex.ofReal_add, add_mul]

private lemma sub_eval (L w t : ℝ) (n : ℕ) (hn : 0 < (n:ℝ)) :
    part L w n (Real.log n - t) =
    ph (w*L) * (ph (-(w*t)) * (↑(Real.exp (-2 * |t-L| - t/2) * Λ n) : ℂ)) := by
  have hs : Real.sqrt n = Real.exp (Real.log n / 2) := by
    rw [← Real.log_sqrt hn.le, Real.exp_log (Real.sqrt_pos.mpr hn)]
  have hr : Real.exp ((Real.log n - t)/2) *
      (Λ n * Real.exp (-2 * |Real.log n - (L + (Real.log n - t))|) / Real.sqrt n) =
      Real.exp (-2 * |t-L| - t/2) * Λ n := by
    rw [show Real.log n - (L + (Real.log n - t)) = t-L by ring, hs,
      div_eq_mul_inv _ (Real.exp (Real.log n / 2)), ← Real.exp_neg]
    calc
      _ = Real.exp ((Real.log n - t)/2) * Real.exp (-2 * |t-L|) *
          Real.exp (-(Real.log n/2)) * Λ n := by ring
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have hp : ph (w*(L+(Real.log n - t))) * ph (-(w * Real.log n)) =
      ph (w*L) * ph (-(w*t)) := by
    rw [phase_mul, phase_mul]
    congr 1
    ring
  unfold part raw
  rw [← hr, Complex.ofReal_mul, ← mul_assoc (ph (w*L)), ← hp]
  ring

private def box (t : ℝ) : Finset ℕ := Finset.Icc 1 ⌊Real.exp t⌋₊

private lemma box_mem {t : ℝ} {n : ℕ} (hn : 0 < n) :
    n ∈ box t ↔ Real.log n ≤ t := by
  rw [box, Finset.mem_Icc, Nat.le_floor_iff (Real.exp_pos _).le,
    Real.log_le_iff_le_exp (by exact_mod_cast hn)]
  exact and_iff_right hn

private lemma step_sum (L h w t : ℝ) (hh : 0 < h) :
    (∑' n, back L h w n t) =
      ph (w*L) * (ph (-(w*t)) * (↑(Real.exp (-2 * |t-L| - t/2) *
        ((∑ n ∈ box (t+h), Λ n) - ∑ n ∈ box t, Λ n)) : ℂ)) := by
  have sub : box t ⊆ box (t+h) := by
    intro n hn
    have hp : 0 < n := (Finset.mem_Icc.mp hn).1
    exact (box_mem hp).mpr (((box_mem hp).mp hn).trans (by linarith))
  have he {n : ℕ} (hp : 0 < n) : n ∈ box (t+h) \ box t ↔
      Real.log n - t ∈ Set.Ioc 0 h := by
    rw [Finset.mem_sdiff, box_mem hp, box_mem hp, Set.mem_Ioc, not_le]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨a,b⟩
      exact ⟨by linarith, by linarith⟩
  rw [← Finset.sum_sdiff_eq_sub sub, tsum_eq_sum (s := box (t+h) \ box t)]
  · rw [Finset.mul_sum, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hp : 0 < n := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hn).1).1
    unfold back
    rw [Set.indicator_of_mem ((he hp).mp hn)]
    exact sub_eval L w t n (by exact_mod_cast hp)
  · intro n hn
    by_cases hz : n = 0
    · subst n
      unfold back
      simp [Set.indicator, part, raw]
    · exact Set.indicator_of_notMem (mt (he (Nat.pos_of_ne_zero hz)).mpr hn) _

theorem identity (L h w : ℝ) (hL : 0 ≤ L) (hh : 0 < h) (hh1 : h ≤ 1) :
    IntegrableOn (fun u : ℝ => (Real.exp (u/2) : ℂ) * wave (L+u) w) (Set.Ioc 0 h) ∧
    (∫ u in Set.Ioc (0:ℝ) h, (Real.exp (u/2) : ℂ) * wave (L+u) w) =
      ph (w*L) * four L h w := by
  obtain ⟨ha, hb, hab⟩ := reflected L h w
  obtain ⟨hp, hq, hpq⟩ := identityPole L h w hL hh hh1
  have e1 : (fun u : ℝ => (Real.exp (u/2) : ℂ) * wave (L+u) w) =
      fun u : ℝ => (∑' n, part L w n u) -
        (Real.exp (u/2) : ℂ) * (ph (w*(L+u)) * pole (L+u) w) := by
    funext u
    simp only [wave, part, mul_sub, tsum_mul_left]
  have e2 : (fun t : ℝ => ph (w*L) * (ph (-(w*t)) * (f L h t : ℂ))) =
      fun t : ℝ => (∑' n, back L h w n t) - ph (w*L) * (ph (-(w*t)) *
        (↑(Real.exp (-2 * |t-L| - t/2) * (Real.exp (t+h) - Real.exp t)) : ℂ)) := by
    funext t
    rw [step_sum L h w t hh]
    unfold f delta R box
    push_cast
    ring
  rw [e1]
  refine ⟨ha.sub hp, ?_⟩
  unfold four
  rw [integral_sub ha hp, hab, hpq, ← integral_const_mul (ph (w*L))
    (fun t : ℝ => ph (-(w*t)) * (f L h t : ℂ)), e2,
    integral_sub hb (hq.const_mul (ph (w*L))), integral_const_mul]

end StepZ
