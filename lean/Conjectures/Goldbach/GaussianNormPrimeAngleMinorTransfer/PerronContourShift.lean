import Mathlib
import Conjectures.Goldbach.GaussianNormPrimeAngleMinorTransfer.LogDerivBorelCaratheodory
import Conjectures.Goldbach.GaussianNormPrimeAngleMinorTransfer.TwoSquaresUnique
-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 3B: Zero-Residue Smoothed Perron Contour Shift to `Re(s) = 55 / 100`

Using the holomorphic logarithm `G` of `gGrossenLFunctionM (liftDirichletToGaussian q χ) (8 * k)`
on `{s | 1 / 2 < s.re}` and the Borel–Carathéodory log-derivative bound from Stage 3A:
1. Sets up the self-contained piecewise-linear smoothed Perron cutoff `cutoff x h` and its
   Mellin kernel `kernel x h s` (quadratic vertical decay, analytic on `{s | 0 < s.re}`).
2. Shifts `∫ t : ℝ, (-deriv G (2 + t * I)) * kernel N h (2 + t * I)` to `Re(s) = 55 / 100`
   with ZERO pole residue at `s = 1` (since `G` is analytic on the entire half-plane `Re(s) > 1/2`).
3. Bounds the vertical integral on `Re(s) = 55 / 100` with `h = N^(55/100)`, removes smoothing
   error, `p = 2`, and prime powers `p^r (r ≥ 2)`, yielding the explicit sharp bound:
   `‖twistedHeckePrimeSum q k N χ‖ ≤ 10 ^ 8 * N ^ (55 / 100) * (Real.log (2 * q * k * N)) ^ 2`.
-/

namespace GaussianNormMinor

open scoped BigOperators Classical Topology Pointwise
open Complex MeasureTheory Set Filter GaussianChen
open Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

noncomputable section

/-! ### Part 1: Self-contained smoothed Perron Mellin inversion -/

namespace SmoothPerron

/-- Piecewise linear function supported on `[0, x]`. -/
def triangle (x t : ℝ) : ℂ := (max (x - t) 0 : ℝ)

/-- Continuous piecewise-linear cutoff equal to `1` on `[0, x]` and `0` on `[x + h, ∞)`. -/
def cutoff (x h t : ℝ) : ℂ := (triangle (x + h) t - triangle x t) / (h : ℂ)

/-- Mellin transform of `cutoff x h`, with quadratic vertical decay. -/
def kernel (x h : ℝ) (s : ℂ) : ℂ :=
  (((x + h : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)) / ((h : ℂ) * s * (s + 1))

private lemma shift_nonzero {s : ℂ} (hs : 0 < s.re) : s + 1 ≠ 0 := by
  intro he
  have hz := congrArg Complex.re he
  simp only [add_re, one_re, zero_re] at hz
  linarith

private lemma triangle_one_hasMellin {s : ℂ} (hs : 0 < s.re) :
    HasMellin (triangle 1) s (1 / (s * (s + 1))) := by
  have h1 := hasMellin_one_Ioc hs
  have h2 := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simp only [one_re]; linarith)
  have hdiff := hasMellin_sub h1.1 h2.1
  have heq : EqOn (triangle 1)
      (fun t => (Ioc 0 1).indicator (fun _ : ℝ => 1 : ℝ → ℂ) t -
        (Ioc 0 1).indicator (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) t) (Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := ht
    by_cases ht1 : t ≤ 1
    · have hm : t ∈ Ioc (0 : ℝ) 1 := ⟨ht0, ht1⟩
      simp [triangle, hm, max_eq_left (sub_nonneg.mpr ht1)]
    · have hm : t ∉ Ioc (0 : ℝ) 1 := fun h => ht1 h.2
      simp [triangle, hm, max_eq_right (sub_nonpos.mpr (le_of_not_ge ht1))]
  have heqMul : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • triangle 1 t) _ (Ioi 0) :=
    fun t ht => congrArg (fun w : ℂ => (t : ℂ) ^ (s - 1) • w) (heq ht)
  refine ⟨(integrableOn_congr_fun heqMul measurableSet_Ioi).2 hdiff.1, ?_⟩
  have h0 : s ≠ 0 := fun hz => by simp [hz] at hs
  calc
    mellin (triangle 1) s = _ := setIntegral_congr_fun measurableSet_Ioi heqMul
    _ = _ := hdiff.2
    _ = _ := by
      rw [h1.2, h2.2]
      field_simp [h0, shift_nonzero hs]
      ring

lemma triangle_hasMellin {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (triangle x) s ((x : ℂ) ^ (s + 1) / (s * (s + 1))) := by
  have h1 := triangle_one_hasMellin hs
  have hxInv : 0 < x⁻¹ := inv_pos.mpr hx
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hscale : triangle x = fun t => (x : ℂ) • triangle 1 (x⁻¹ * t) := by
    funext t
    have hxmul : x * (1 - x⁻¹ * t) = x - t := by field_simp [hx.ne']
    simp only [triangle, smul_eq_mul, ← ofReal_mul, mul_max_of_nonneg _ _ hx.le,
      mul_zero, hxmul]
  have hscaled := (MellinConvergent.comp_mul_left hxInv).mpr h1.1
  have hsmul := hasMellin_const_smul hscaled (x : ℂ)
  refine ⟨hscale ▸ hsmul.1, ?_⟩
  rw [hscale, hsmul.2, mellin_comp_mul_left _ _ hxInv, h1.2, ofReal_inv,
    inv_cpow_ofReal_nonneg hx.le, cpow_neg, inv_inv, cpow_add _ _ hxC, cpow_one]
  simp only [smul_eq_mul]
  ring

lemma cutoff_hasMellin {x h : ℝ} (hx : 0 < x) (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (cutoff x h) s (kernel x h s) := by
  have hLeft := triangle_hasMellin hx hs
  have hRight := triangle_hasMellin (add_pos hx hh) hs
  have hsub := hasMellin_sub hRight.1 hLeft.1
  refine ⟨hsub.1.div_const _, ?_⟩
  change mellin (fun t => (triangle (x + h) t - triangle x t) / (h : ℂ)) s = _
  rw [mellin_div_const, hsub.2, hRight.2, hLeft.2, ← sub_div, div_div, kernel]
  congr 1
  ring

lemma kernel_eq_interval {x h : ℝ} {s : ℂ} (hs : 0 < s.re) :
    kernel x h s = (∫ y in x..x + h, (y : ℂ) ^ s) / ((h : ℂ) * s) := by
  rw [integral_cpow (Or.inl (show -1 < s.re by linarith)), div_div, kernel]
  congr 1
  ring

lemma norm_kernel_le {x h : ℝ} (hx : 0 < x) (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    ‖kernel x h s‖ ≤ (x + h) ^ s.re / ‖s‖ := by
  have h0 : s ≠ 0 := fun hz => by simp [hz] at hs
  have hb : ∀ y ∈ uIoc x (x + h), ‖(y : ℂ) ^ s‖ ≤ (x + h) ^ s.re := by
    intro y hy
    rw [uIoc_of_le (le_add_of_nonneg_right hh.le)] at hy
    have hy0 := hx.trans hy.1
    rw [norm_cpow_eq_rpow_re_of_pos hy0]
    exact Real.rpow_le_rpow hy0.le hy.2 hs.le
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [show x + h - x = h by ring, abs_of_pos hh] at hi
  rw [kernel_eq_interval hs, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  calc
    _ ≤ (x + h) ^ s.re * h / (h * ‖s‖) :=
      div_le_div_of_nonneg_right hi (mul_nonneg hh.le (norm_nonneg s))
    _ = _ := by field_simp [hh.ne', norm_ne_zero_iff.mpr h0]

lemma norm_kernel_le_tail {x h : ℝ} (hx : 0 < x) (hh : 0 < h) {s : ℂ} :
    ‖kernel x h s‖ ≤
      ((x + h) ^ (s.re + 1) + x ^ (s.re + 1)) / (h * ‖s‖ * ‖s + 1‖) := by
  rw [kernel, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_cpow_eq_rpow_re_of_pos (add_pos hx hh), norm_cpow_eq_rpow_re_of_pos hx,
    Complex.add_re, Complex.one_re]

lemma cutoff_continuous (x h : ℝ) : Continuous (cutoff x h) := by
  unfold cutoff triangle
  fun_prop

lemma kernel_verticalIntegrable {x h σ : ℝ} (hx : 0 < x) (hh : 0 < h) (hσ : 0 < σ) :
    VerticalIntegrable (kernel x h) σ := by
  let A := (x + h) ^ (σ + 1) + x ^ (σ + 1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have h₀ (t : ℝ) : ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    exact hσ.ne' this
  have h₁ (t : ℝ) : ((σ : ℂ) + (t : ℂ) * I) + 1 ≠ 0 := shift_nonzero (by simpa using hσ)
  have hcontinuous : Continuous (fun t : ℝ => kernel x h ((σ : ℂ) + (t : ℂ) * I)) := by
    let line (t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hline : Continuous line := continuous_const.add (continuous_ofReal.mul continuous_const)
    have hshift : Continuous (fun t => line t + 1) := hline.add continuous_const
    have hp (b : ℝ) (hb : 0 < b) : Continuous (fun t => (b : ℂ) ^ (line t + 1)) := by
      simp_rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hb.ne')]
      exact continuous_exp.comp (continuous_const.mul hshift)
    change Continuous fun t => kernel x h (line t)
    unfold kernel
    refine ((hp (x + h) (add_pos hx hh)).sub (hp x hx)).div
      ((continuous_const.mul hline).mul hshift) fun t => ?_
    exact mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hh.ne') (h₀ t)) (h₁ t)
  have hb := (integrable_inv_one_add_mul_sq (inv_ne_zero hσ.ne')).const_mul (A / (h * σ ^ 2))
  apply hb.mono' hcontinuous.aestronglyMeasurable
  filter_upwards with t
  let z : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hzRe : z.re = σ := by simp [z]
  have hzIm : z.im = t := by simp [z]
  have hzSquare : ‖z‖ ^ 2 = σ ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, normSq_apply, hzRe, hzIm]; ring
  have hzNextSquare : ‖z + 1‖ ^ 2 = (σ + 1) ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero, hzRe, hzIm]
    ring
  have hn : ‖z‖ ≤ ‖z + 1‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hzSquare, hzNextSquare]; nlinarith
  have hden : h * σ ^ 2 * (1 + (σ⁻¹ * t) ^ 2) ≤ h * ‖z‖ * ‖z + 1‖ := by
    calc
      _ = h * (σ ^ 2 + t ^ 2) := by field_simp [hσ.ne']
      _ = h * (‖z‖ * ‖z‖) := by rw [← hzSquare, pow_two]
      _ ≤ h * (‖z‖ * ‖z + 1‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (norm_nonneg _)) hh.le
      _ = _ := by ring
  calc
    _ ≤ A / (h * ‖z‖ * ‖z + 1‖) := by simpa [hzRe, A] using norm_kernel_le_tail hx hh (s := z)
    _ ≤ A / (h * σ ^ 2 * (1 + (σ⁻¹ * t) ^ 2)) :=
      div_le_div_of_nonneg_left hA (by positivity) hden
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

lemma mellinInv_kernel_eq {x h σ y : ℝ} (hx : 0 < x) (hh : 0 < h) (hσ : 0 < σ)
    (hy : 0 < y) : mellinInv σ (kernel x h) y = cutoff x h y := by
  have hline (t : ℝ) : mellin (cutoff x h) ((σ : ℂ) + (t : ℂ) * I) =
      kernel x h ((σ : ℂ) + (t : ℂ) * I) :=
    (cutoff_hasMellin hx hh (by simpa using hσ)).2
  have hvert : VerticalIntegrable (mellin (cutoff x h)) σ := by
    unfold VerticalIntegrable
    simp only [hline]
    exact kernel_verticalIntegrable hx hh hσ
  have hm := (cutoff_hasMellin hx hh (s := (σ : ℂ)) (by simpa using hσ)).1
  have hi := mellinInv_mellin_eq σ (cutoff x h) hy hm hvert (cutoff_continuous x h).continuousAt
  simpa only [mellinInv, hline] using hi

lemma cutoff_eq_one {x h t : ℝ} (hh : 0 < h) (ht : t ≤ x) : cutoff x h t = 1 := by
  unfold cutoff triangle
  rw [max_eq_left (by linarith : 0 ≤ x + h - t), max_eq_left (sub_nonneg.mpr ht),
    ← ofReal_sub, show x + h - t - (x - t) = h by ring,
    div_self (ofReal_ne_zero.mpr hh.ne')]

lemma cutoff_eq_zero {x h t : ℝ} (hh : 0 ≤ h) (ht : x + h ≤ t) : cutoff x h t = 0 := by
  unfold cutoff triangle
  rw [max_eq_right (sub_nonpos.mpr ht), max_eq_right (by linarith : x - t ≤ 0)]
  simp

lemma norm_cutoff_le_one (x : ℝ) {h : ℝ} (hh : 0 < h) (t : ℝ) : ‖cutoff x h t‖ ≤ 1 := by
  by_cases ht : t ≤ x
  · simp [cutoff_eq_one hh ht]
  by_cases hu : x + h ≤ t
  · simp [cutoff_eq_zero hh.le hu]
  unfold cutoff triangle
  have hp : 0 ≤ x + h - t := by linarith [le_of_not_ge hu]
  rw [max_eq_left hp, max_eq_right (sub_nonpos.mpr (le_of_not_ge ht)), ofReal_zero,
    sub_zero, ← ofReal_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (div_le_one hh).mpr (by linarith [le_of_not_ge ht])

lemma kernel_analytic {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    AnalyticOnNhd ℂ (kernel x h) {s | 0 < s.re} := by
  intro s hs
  have hsR : 0 < s.re := hs
  have hs0 : s ≠ 0 := fun hz => by simp [hz] at hsR
  have hshift : AnalyticAt ℂ (fun z : ℂ => z + 1) s := analyticAt_id.add analyticAt_const
  have hp (a : ℝ) (ha : 0 < a) : AnalyticAt ℂ (fun z : ℂ => (a : ℂ) ^ (z + 1)) s := by
    simp_rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr ha.ne')]
    exact (analyticAt_const.mul hshift).cexp'
  exact ((hp (x + h) (add_pos hx hh)).sub (hp x hx)).div
    ((analyticAt_const.mul analyticAt_id).mul hshift)
    (mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hh.ne') hs0) (shift_nonzero hsR))

lemma norm_cutoff_sub_sharp (a : ℕ → ℂ) (X : ℕ) {h M : ℝ} (hh : 0 < h) (hM : 0 ≤ M)
    (ha : ∀ n : ℕ, (n : ℝ) ≤ (X : ℝ) + h → ‖a n‖ ≤ M) :
    ‖(∑' n, a n * cutoff (X : ℝ) h n) - ∑ n ∈ Finset.range (X + 1), a n‖ ≤ h * M := by
  let B := ⌊(X : ℝ) + h⌋₊
  have hXB : X ≤ B := Nat.le_floor (le_add_of_nonneg_right hh.le)
  have hB : (B : ℝ) ≤ (X : ℝ) + h := Nat.floor_le (by positivity)
  have hfinite : (∑' n, a n * cutoff (X : ℝ) h n) =
      ∑ n ∈ Finset.range (B + 1), a n * cutoff (X : ℝ) h n := by
    apply tsum_eq_sum
    intro n hn
    have hnB : B + 1 ≤ n := by rw [Finset.mem_range] at hn; omega
    have hnBR : (B : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnB
    have htop : (X : ℝ) + h < (B : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [cutoff_eq_zero hh.le (htop.le.trans hnBR), mul_zero]
  have hbelow : (∑ n ∈ Finset.range (X + 1), a n * cutoff (X : ℝ) h n) =
      ∑ n ∈ Finset.range (X + 1), a n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnX : n ≤ X := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [cutoff_eq_one hh (by exact_mod_cast hnX), mul_one]
  have hcount : ((Finset.Ico (X + 1) (B + 1)).card : ℝ) ≤ h := by
    rw [Nat.card_Ico, Nat.add_sub_add_right, Nat.cast_sub hXB]
    linarith
  rw [hfinite, ← Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right hXB 1),
    hbelow, add_sub_cancel_left]
  calc
    _ ≤ ∑ n ∈ Finset.Ico (X + 1) (B + 1), ‖a n * cutoff (X : ℝ) h n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Ico (X + 1) (B + 1), M := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hnB : n ≤ B := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hn).2
      have hnBR : (n : ℝ) ≤ (B : ℝ) := by exact_mod_cast hnB
      rw [norm_mul]
      calc
        _ ≤ ‖a n‖ * 1 := mul_le_mul_of_nonneg_left (norm_cutoff_le_one X hh n) (norm_nonneg _)
        _ ≤ M := by simpa only [mul_one] using ha n (hnBR.trans hB)
    _ = ((Finset.Ico (X + 1) (B + 1)).card : ℝ) * M := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount hM

private lemma term_norm_vertical (a : ℕ → ℂ) (σ t : ℝ) (n : ℕ) :
    ‖LSeries.term a ((σ : ℂ) + (t : ℂ) * I) n‖ = ‖LSeries.term a (σ : ℂ) n‖ := by
  by_cases hn : n = 0
  · subst n; simp
  · simp only [LSeries.term_of_ne_zero hn, norm_div,
      norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), add_re, ofReal_re, mul_I_re, ofReal_im,
      neg_zero, add_zero]

private lemma term_continuous_vertical (a : ℕ → ℂ) (σ : ℝ) (n : ℕ) :
    Continuous (fun t : ℝ => LSeries.term a ((σ : ℂ) + (t : ℂ) * I) n) := by
  by_cases hn : n = 0
  · subst n
    simpa only [LSeries.term_zero] using (continuous_const : Continuous fun _ : ℝ => (0 : ℂ))
  · have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hline : Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * I) :=
      continuous_const.add (continuous_ofReal.mul continuous_const)
    simp_rw [LSeries.term_of_ne_zero hn, cpow_def_of_ne_zero hnC]
    exact continuous_const.div (continuous_exp.comp (continuous_const.mul hline))
      (fun _ => exp_ne_zero _)

lemma cutoff_tsum_eq_vertical (a : ℕ → ℂ) (ha0 : a 0 = 0)
    {x h σ : ℝ} (hx : 0 < x) (hh : 0 < h) (hσ : 0 < σ)
    (hAbs : Summable fun n => ‖LSeries.term a (σ : ℂ) n‖) :
    (∑' n, a n * cutoff x h n) =
      (1 / (2 * Real.pi)) • (∫ t : ℝ,
        LSeries a ((σ : ℂ) + (t : ℂ) * I) * kernel x h ((σ : ℂ) + (t : ℂ) * I)) := by
  let z (t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * I
  let F (n : ℕ) (t : ℝ) : ℂ := LSeries.term a (z t) n * kernel x h (z t)
  have hK : Integrable (fun t : ℝ => kernel x h (z t)) := kernel_verticalIntegrable hx hh hσ
  have hN (n : ℕ) (t : ℝ) : ‖F n t‖ =
      ‖LSeries.term a (σ : ℂ) n‖ * ‖kernel x h (z t)‖ := by
    dsimp only [F]; rw [norm_mul, term_norm_vertical]
  have hF (n : ℕ) : Integrable (F n) := by
    refine (hK.norm.const_mul ‖LSeries.term a (σ : ℂ) n‖).mono' ?_ ?_
    · exact (term_continuous_vertical a σ n).aestronglyMeasurable.mul hK.aestronglyMeasurable
    · filter_upwards with t; exact le_of_eq (hN n t)
  have hFsum : Summable fun n => ∫ t : ℝ, ‖F n t‖ := by
    simp_rw [hN, integral_const_mul]; exact hAbs.mul_right _
  have hInv (n : ℕ) : a n * cutoff x h n =
      (1 / (2 * Real.pi)) • (∫ t : ℝ, F n t) := by
    by_cases hn : n = 0
    · subst n; simp [F, ha0]
    have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [← mellinInv_kernel_eq hx hh hσ hnR]
    unfold mellinInv
    simp only [F, z, LSeries.term_def₀ ha0, ofReal_natCast, smul_eq_mul, mul_assoc]
    rw [integral_const_mul]
    simp only [Algebra.smul_def]; ring
  calc
    _ = ∑' n, (1 / (2 * Real.pi)) • (∫ t : ℝ, F n t) := tsum_congr hInv
    _ = (1 / (2 * Real.pi)) • (∑' n, ∫ t : ℝ, F n t) := tsum_const_smul'' _
    _ = (1 / (2 * Real.pi)) • (∫ t : ℝ, ∑' n, F n t) :=
      congrArg ((1 / (2 * Real.pi)) • ·) (integral_tsum_of_summable_integral_norm hF hFsum)
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      simp only [F, z, LSeries, tsum_mul_right]

end SmoothPerron

/-! ### Part 2: Elementary integral helpers & vertical contour shift -/

private lemma log_le_two_sqrt {u : ℝ} (hu : 0 < u) : Real.log u ≤ 2 * Real.sqrt u := by
  have hs : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have h1 : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log u = 2 * Real.log (Real.sqrt u) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt hu.le]
  linarith

private lemma integrable_vertical_deriv_mul_kernel {q k : ℕ} [NeZero q] (hk : 1 ≤ k)
    (χ : DirichletCharacter ℂ q) {G : ℂ → ℂ}
    (hGan : AnalyticOnNhd ℂ G {s : ℂ | 1 / 2 < s.re})
    (hGexp : ∀ s : ℂ, 1 / 2 < s.re →
      gGrossenLFunctionM (liftDirichletToGaussian q χ) (8 * (k : ℤ)) s = Complex.exp (G s))
    (hGeq : ∀ s : ℂ, 1 < s.re →
      G s = LSeries (gGrossenLogCoeffM (liftDirichletToGaussian q χ) (8 * (k : ℤ))) s)
    {x h σ : ℝ} (hx : 1 ≤ x) (hh : 0 < h) (hσ_lo : 55 / 100 ≤ σ) (hσ_hi : σ ≤ 2) :
    Integrable (fun t : ℝ => (-deriv G ((σ : ℂ) + (t : ℂ) * I)) *
      SmoothPerron.kernel x h ((σ : ℂ) + (t : ℂ) * I)) := by
  set F : ℂ → ℂ := fun s => (-deriv G s) * SmoothPerron.kernel x h s
  have hF_an : AnalyticOnNhd ℂ F {s : ℂ | 1 / 2 < s.re} := by
    intro s hs
    have hs_re : (1 / 2 : ℝ) < s.re := hs
    exact (hGan.deriv s hs).neg.mul (SmoothPerron.kernel_analytic (by linarith) hh s (show (0 : ℝ) < s.re by linarith))
  have hline : Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * I) :=
    continuous_const.add (continuous_ofReal.mul continuous_const)
  have hF_cont : Continuous (fun t : ℝ => F ((σ : ℂ) + (t : ℂ) * I)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (hF_an _ (by simp; linarith)).continuousAt.comp hline.continuousAt
  -- Bound on `Ioi 1` by `C * t ^ (-3/2)`
  set A : ℝ := 400000 * (2 * Real.sqrt (6 * (q : ℝ) * (k : ℝ))) *
    (((x + h) ^ (σ + 1) + x ^ (σ + 1)) / h)
  have hdom_pos : ∀ t : ℝ, 1 ≤ |t| →
      ‖F ((σ : ℂ) + (t : ℂ) * I)‖ ≤ A * |t| ^ (-(3 / 2 : ℝ)) := by
    intro t ht
    set s : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hs_re : s.re = σ := by simp [s]
    have hs_im : s.im = t := by simp [s]
    have hd_bd := norm_deriv_log_le_strip hk χ hGan hGexp hGeq (s := s) (by linarith) (by linarith)
    rw [hs_im] at hd_bd
    have hlog_bd : Real.log (2 * (q : ℝ) * (k : ℝ) * (|t| + 2)) ≤
        2 * Real.sqrt (6 * (q : ℝ) * (k : ℝ)) * Real.sqrt |t| := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.one_le
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hqk1 : (1 : ℝ) ≤ (q : ℝ) * (k : ℝ) := by nlinarith
      have hle : 2 * (q : ℝ) * (k : ℝ) * (|t| + 2) ≤ 6 * (q : ℝ) * (k : ℝ) * |t| := by nlinarith
      calc Real.log (2 * (q : ℝ) * (k : ℝ) * (|t| + 2))
          ≤ Real.log (6 * (q : ℝ) * (k : ℝ) * |t|) := Real.log_le_log (by positivity) hle
        _ ≤ 2 * Real.sqrt (6 * (q : ℝ) * (k : ℝ) * |t|) := log_le_two_sqrt (by positivity)
        _ = 2 * Real.sqrt (6 * (q : ℝ) * (k : ℝ)) * Real.sqrt |t| := by
            rw [Real.sqrt_mul (by positivity)]; ring
    have hk_bd : ‖SmoothPerron.kernel x h s‖ ≤
        ((x + h) ^ (σ + 1) + x ^ (σ + 1)) / (h * |t| ^ 2) := by
      have h1 := SmoothPerron.norm_kernel_le_tail (by linarith : 0 < x) hh (s := s)
      rw [hs_re] at h1
      have hn1 : |t| ≤ ‖s‖ := by rw [← hs_im]; exact Complex.abs_im_le_norm s
      have hn2 : |t| ≤ ‖s + 1‖ := by
        have : (s + 1).im = t := by simp [s]
        rw [← this]; exact Complex.abs_im_le_norm (s + 1)
      have hden : h * |t| ^ 2 ≤ h * ‖s‖ * ‖s + 1‖ := by
        have : |t| * |t| ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul hn1 hn2 (by positivity) (norm_nonneg _)
        nlinarith [sq |t|]
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    have ht_pos : 0 < |t| := by linarith
    have hrpow : Real.sqrt |t| / |t| ^ 2 = |t| ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, show |t| ^ 2 = |t| ^ (2 : ℝ) by rw [Real.rpow_two],
        ← Real.rpow_sub ht_pos]
      norm_num
    calc ‖F s‖ = ‖deriv G s‖ * ‖SmoothPerron.kernel x h s‖ := by dsimp only [F]; rw [norm_mul, norm_neg]
      _ ≤ (400000 * (2 * Real.sqrt (6 * (q : ℝ) * (k : ℝ)) * Real.sqrt |t|)) *
          (((x + h) ^ (σ + 1) + x ^ (σ + 1)) / (h * |t| ^ 2)) :=
          mul_le_mul (hd_bd.trans (mul_le_mul_of_nonneg_left hlog_bd (by norm_num)))
            hk_bd (norm_nonneg _) (by positivity)
      _ = A * (Real.sqrt |t| / |t| ^ 2) := by dsimp only [A]; ring
      _ = A * |t| ^ (-(3 / 2 : ℝ)) := by rw [hrpow]
  have hint_pos : IntegrableOn (fun t : ℝ => F ((σ : ℂ) + (t : ℂ) * I)) (Ioi 1) := by
    have hpow : IntegrableOn (fun t : ℝ => A * t ^ (-(3 / 2 : ℝ))) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one).const_mul A
    refine hpow.mono' hF_cont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : (1 : ℝ) < t := ht
    have htabs : |t| = t := abs_of_pos (lt_trans zero_lt_one ht1)
    have h1 := hdom_pos t (by linarith [htabs])
    rwa [htabs] at h1
  have hint_neg : IntegrableOn (fun t : ℝ => F ((σ : ℂ) + (t : ℂ) * I)) (Iio (-1)) := by
    have hpow : IntegrableOn (fun t : ℝ => A * t ^ (-(3 / 2 : ℝ))) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one).const_mul A
    have href : IntegrableOn (fun t : ℝ => F ((σ : ℂ) + ((-t : ℝ) : ℂ) * I)) (Ioi 1) := by
      refine hpow.mono' (hF_cont.comp continuous_neg).aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : (1 : ℝ) < t := ht
      have htabs : |-t| = t := by rw [abs_neg, abs_of_pos (lt_trans zero_lt_one ht1)]
      have h1 := hdom_pos (-t) (by linarith [htabs])
      rwa [htabs] at h1
    have hcomp := href.comp_neg
    have hpre : -Ioi (1 : ℝ) = Iio (-1 : ℝ) := by
      ext t; simp [lt_neg]
    rw [hpre] at hcomp
    simpa using hcomp
  have hint_mid : IntegrableOn (fun t : ℝ => F ((σ : ℂ) + (t : ℂ) * I)) (Icc (-1) 1) :=
    hF_cont.continuousOn.integrableOn_Icc
  have huniv : (Set.univ : Set ℝ) = (Iio (-1) ∪ Icc (-1) 1) ∪ Ioi 1 := by
    ext t; simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
    by_cases h1 : t < -1
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : t ≤ 1
      · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
      · exact Or.inr (by linarith)
  rw [← integrableOn_univ, huniv]
  exact (hint_neg.union hint_mid).union hint_pos

/-- Zero-residue contour shift of `(-deriv G s) * kernel x h s` from `Re(s) = 2` to `Re(s) = 55 / 100`. -/
lemma contour_shift_two_to_55 {q k : ℕ} [NeZero q] (hk : 1 ≤ k)
    (χ : DirichletCharacter ℂ q) {G : ℂ → ℂ}
    (hGan : AnalyticOnNhd ℂ G {s : ℂ | 1 / 2 < s.re})
    (hGexp : ∀ s : ℂ, 1 / 2 < s.re →
      gGrossenLFunctionM (liftDirichletToGaussian q χ) (8 * (k : ℤ)) s = Complex.exp (G s))
    (hGeq : ∀ s : ℂ, 1 < s.re →
      G s = LSeries (gGrossenLogCoeffM (liftDirichletToGaussian q χ) (8 * (k : ℤ))) s)
    {x h : ℝ} (hx : 1 ≤ x) (hh : 0 < h) :
    (∫ t : ℝ, (-deriv G ((2 : ℂ) + (t : ℂ) * I)) * SmoothPerron.kernel x h ((2 : ℂ) + (t : ℂ) * I)) =
    (∫ t : ℝ, (-deriv G (((55 / 100 : ℝ) : ℂ) + (t : ℂ) * I)) *
      SmoothPerron.kernel x h (((55 / 100 : ℝ) : ℂ) + (t : ℂ) * I)) := by
  set F : ℂ → ℂ := fun s => (-deriv G s) * SmoothPerron.kernel x h s
  have hF_an : AnalyticOnNhd ℂ F {s : ℂ | 1 / 2 < s.re} := fun s hs => by
    have hs_re : (1 / 2 : ℝ) < s.re := hs
    exact (hGan.deriv s hs).neg.mul (SmoothPerron.kernel_analytic (by linarith) hh s (show (0 : ℝ) < s.re by linarith))
  have hint2 : Integrable (fun t : ℝ => F ((2 : ℂ) + (t : ℂ) * I)) := by
    simpa [F] using integrable_vertical_deriv_mul_kernel hk χ hGan hGexp hGeq hx hh
      (σ := 2) (by norm_num) le_rfl
  have hint55 : Integrable (fun t : ℝ => F (((55 / 100 : ℝ) : ℂ) + (t : ℂ) * I)) := by
    simpa [F] using integrable_vertical_deriv_mul_kernel hk χ hGan hGexp hGeq hx hh
      (σ := 55 / 100) le_rfl (by norm_num)
  -- Rectangle integral identity for every `T ≥ 2`
  have hrect : ∀ T : ℝ, 2 ≤ T →
      (∫ u in (55 / 100 : ℝ)..2, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ u in (55 / 100 : ℝ)..2, F ((u : ℂ) + (T : ℂ) * I)) +
      I * (∫ t in (-T)..T, F ((2 : ℂ) + (t : ℂ) * I)) -
      I * (∫ t in (-T)..T, F (((55 / 100 : ℝ) : ℂ) + (t : ℂ) * I)) = 0 := by
    intro T hT
    set z : ℂ := ((55 / 100 : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * I
    set w : ℂ := (2 : ℂ) + (T : ℂ) * I
    have hzre : z.re = 55 / 100 := by simp [z]
    have hzim : z.im = -T := by simp [z]
    have hwre : w.re = 2 := by simp [w]
    have hwim : w.im = T := by simp [w]
    have hsub_rect : ∀ s ∈ uIcc z.re w.re ×ℂ uIcc z.im w.im, (1 / 2 : ℝ) < s.re := by
      intro s hs
      have h1 : s.re ∈ uIcc (55 / 100 : ℝ) 2 := by simpa [hzre, hwre] using hs.1
      rw [uIcc_of_le (by norm_num)] at h1
      linarith [h1.1]
    have hc := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable F z w ∅
      Set.countable_empty
      (fun s hs => (hF_an s (hsub_rect s hs)).continuousAt.continuousWithinAt)
      (fun s hs => (hF_an s (by
        have h1 : min z.re w.re < s.re := hs.1.1.1
        rw [hzre, hwre, min_eq_left (by norm_num)] at h1
        exact show (1 / 2 : ℝ) < s.re by linarith)).differentiableAt)
    simpa [hzre, hzim, hwre, hwim, smul_eq_mul] using hc
  -- Horizontal edges tend to `0` as `T → +∞`
  have hhoriz : ∀ (sgn : ℝ), sgn = 1 ∨ sgn = -1 →
      Tendsto (fun T : ℝ => ∫ u in (55 / 100 : ℝ)..2, F ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I))
        atTop (𝓝 0) := by
    intro sgn hsgn
    set C0 : ℝ := 2 * (400000 * (4 * (q : ℝ) * (k : ℝ)) * (((x + h) ^ (3 : ℕ) + x ^ (3 : ℕ)) / h))
    have hnorm_le : ∀ T : ℝ, 2 ≤ T →
        ‖∫ u in (55 / 100 : ℝ)..2, F ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤ C0 / T := by
      intro T hT
      have hT_pos : 0 < T := by linarith
      have hsgn_abs : |sgn * T| = T := by
        rcases hsgn with rfl | rfl <;> simp [abs_of_pos hT_pos]
      have hbd : ∀ u ∈ uIoc (55 / 100 : ℝ) 2,
          ‖F ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤
            (400000 * (4 * (q : ℝ) * (k : ℝ)) * (((x + h) ^ (3 : ℕ) + x ^ (3 : ℕ)) / h)) / T := by
        intro u hu
        rw [uIoc_of_le (by norm_num)] at hu
        set s : ℂ := (u : ℂ) + ((sgn * T : ℝ) : ℂ) * I
        have hs_re : s.re = u := by simp [s]
        have hs_im : s.im = sgn * T := by simp [s]
        have hd_bd := norm_deriv_log_le_strip hk χ hGan hGexp hGeq (s := s)
          (by linarith [hu.1]) (by linarith [hu.2])
        rw [hs_im, hsgn_abs] at hd_bd
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.one_le
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hlog_bd : Real.log (2 * (q : ℝ) * (k : ℝ) * (T + 2)) ≤ 4 * (q : ℝ) * (k : ℝ) * T := by
          have hT2 : T + 2 ≤ T ^ 2 := by nlinarith
          have hsqrt : Real.sqrt (T + 2) ≤ T := by
            rw [Real.sqrt_le_left hT_pos.le]; exact hT2
          have hsq1 : Real.sqrt (2 * (q : ℝ) * (k : ℝ)) ≤ 2 * (q : ℝ) * (k : ℝ) := by
            have hge1 : 1 ≤ 2 * (q : ℝ) * (k : ℝ) := by nlinarith
            exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
          calc Real.log (2 * (q : ℝ) * (k : ℝ) * (T + 2))
              ≤ 2 * Real.sqrt (2 * (q : ℝ) * (k : ℝ) * (T + 2)) := log_le_two_sqrt (by positivity)
            _ = 2 * Real.sqrt (2 * (q : ℝ) * (k : ℝ)) * Real.sqrt (T + 2) := by
                rw [Real.sqrt_mul (by positivity)]; ring
            _ ≤ 2 * (2 * (q : ℝ) * (k : ℝ)) * T := by
                have := mul_le_mul hsq1 hsqrt (Real.sqrt_nonneg _) (by positivity)
                linarith
            _ = 4 * (q : ℝ) * (k : ℝ) * T := by ring
        have hk_bd : ‖SmoothPerron.kernel x h s‖ ≤
            ((x + h) ^ (3 : ℕ) + x ^ (3 : ℕ)) / (h * T ^ 2) := by
          have h1 := SmoothPerron.norm_kernel_le_tail (by linarith : 0 < x) hh (s := s)
          rw [hs_re] at h1
          have hnum : (x + h) ^ (u + 1) + x ^ (u + 1) ≤ (x + h) ^ (3 : ℕ) + x ^ (3 : ℕ) := by
            have hxh1 : 1 ≤ x + h := by linarith
            have hp1 : (x + h) ^ (u + 1) ≤ (x + h) ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hxh1 (by linarith [hu.2])
            have hp2 : x ^ (u + 1) ≤ x ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hx (by linarith [hu.2])
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hp1 hp2
            linarith
          have hn1 : T ≤ ‖s‖ := by rw [← hsgn_abs, ← hs_im]; exact Complex.abs_im_le_norm s
          have hn2 : T ≤ ‖s + 1‖ := by
            have : (s + 1).im = sgn * T := by simp [s]
            rw [← hsgn_abs, ← this]; exact Complex.abs_im_le_norm (s + 1)
          have hden : h * T ^ 2 ≤ h * ‖s‖ * ‖s + 1‖ := by
            have : T * T ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul hn1 hn2 hT_pos.le (norm_nonneg _)
            nlinarith [sq T]
          calc ‖SmoothPerron.kernel x h s‖
              ≤ ((x + h) ^ (u + 1) + x ^ (u + 1)) / (h * ‖s‖ * ‖s + 1‖) := h1
            _ ≤ ((x + h) ^ (3 : ℕ) + x ^ (3 : ℕ)) / (h * ‖s‖ * ‖s + 1‖) :=
                div_le_div_of_nonneg_right hnum (by positivity)
            _ ≤ ((x + h) ^ (3 : ℕ) + x ^ (3 : ℕ)) / (h * T ^ 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        calc ‖F s‖ = ‖deriv G s‖ * ‖SmoothPerron.kernel x h s‖ := by dsimp only [F]; rw [norm_mul, norm_neg]
          _ ≤ (400000 * (4 * (q : ℝ) * (k : ℝ) * T)) *
              (((x + h) ^ (3 : ℕ) + x ^ (3 : ℕ)) / (h * T ^ 2)) :=
              mul_le_mul (hd_bd.trans (mul_le_mul_of_nonneg_left hlog_bd (by norm_num)))
                hk_bd (norm_nonneg _) (by positivity)
          _ = (400000 * (4 * (q : ℝ) * (k : ℝ)) * (((x + h) ^ (3 : ℕ) + x ^ (3 : ℕ)) / h)) / T := by
              field_simp [hT_pos.ne']
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      have hlen : |2 - (55 / 100 : ℝ)| ≤ 2 := by norm_num
      calc ‖∫ u in (55 / 100 : ℝ)..2, F ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖
          ≤ ((400000 * (4 * (q : ℝ) * (k : ℝ)) * (((x + h) ^ (3 : ℕ) + x ^ (3 : ℕ)) / h)) / T) *
            |2 - (55 / 100 : ℝ)| := hi
        _ ≤ ((400000 * (4 * (q : ℝ) * (k : ℝ)) * (((x + h) ^ (3 : ℕ) + x ^ (3 : ℕ)) / h)) / T) * 2 :=
            mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = C0 / T := by dsimp only [C0]; ring
    have hzero : Tendsto (fun T : ℝ => C0 / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
    exact hnorm_le T hT
  have hbot : Tendsto (fun T : ℝ => ∫ u in (55 / 100 : ℝ)..2, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by
    simpa [neg_one_mul] using hhoriz (-1) (Or.inr rfl)
  have htop : Tendsto (fun T : ℝ => ∫ u in (55 / 100 : ℝ)..2, F ((u : ℂ) + (T : ℂ) * I))
      atTop (𝓝 0) := by
    simpa [one_mul] using hhoriz 1 (Or.inl rfl)
  have hv2 : Tendsto (fun T : ℝ => ∫ t in (-T)..T, F ((2 : ℂ) + (t : ℂ) * I))
      atTop (𝓝 (∫ t : ℝ, F ((2 : ℂ) + (t : ℂ) * I))) :=
    MeasureTheory.intervalIntegral_tendsto_integral hint2 tendsto_neg_atTop_atBot tendsto_id
  have hv55 : Tendsto (fun T : ℝ => ∫ t in (-T)..T, F (((55 / 100 : ℝ) : ℂ) + (t : ℂ) * I))
      atTop (𝓝 (∫ t : ℝ, F (((55 / 100 : ℝ) : ℂ) + (t : ℂ) * I))) :=
    MeasureTheory.intervalIntegral_tendsto_integral hint55 tendsto_neg_atTop_atBot tendsto_id
  have hcomb : Tendsto (fun T : ℝ =>
      (∫ u in (55 / 100 : ℝ)..2, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ u in (55 / 100 : ℝ)..2, F ((u : ℂ) + (T : ℂ) * I)) +
      I * (∫ t in (-T)..T, F ((2 : ℂ) + (t : ℂ) * I)) -
      I * (∫ t in (-T)..T, F (((55 / 100 : ℝ) : ℂ) + (t : ℂ) * I)))
      atTop (𝓝 (0 - 0 + I * (∫ t : ℝ, F ((2 : ℂ) + (t : ℂ) * I)) -
        I * (∫ t : ℝ, F (((55 / 100 : ℝ) : ℂ) + (t : ℂ) * I)))) :=
    (((hbot.sub htop).add (tendsto_const_nhds.mul hv2)).sub (tendsto_const_nhds.mul hv55))
  have hcomb0 : Tendsto (fun T : ℝ =>
      (∫ u in (55 / 100 : ℝ)..2, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ u in (55 / 100 : ℝ)..2, F ((u : ℂ) + (T : ℂ) * I)) +
      I * (∫ t in (-T)..T, F ((2 : ℂ) + (t : ℂ) * I)) -
      I * (∫ t in (-T)..T, F (((55 / 100 : ℝ) : ℂ) + (t : ℂ) * I)))
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
      exact (hrect T hT).symm)
  have heq0 := tendsto_nhds_unique hcomb hcomb0
  simp only [sub_zero, zero_add, sub_eq_zero] at heq0
  exact mul_left_cancel₀ Complex.I_ne_zero heq0

/-! ### Part 3: Vertical integral bound on `Re(s) = 55 / 100` & sharp prime-sum bound -/

/-- Sharp twisted Hecke prime sum over split primes `p ≤ N`:
`∑_{p ≤ N, p prime, p ≡ 1 (mod 4)} log(p) * cos(8k θ_p) * χ(p)`. -/
def twistedHeckePrimeSum (q k N : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ p ∈ (Finset.Icc 2 N).filter (fun p => p.Prime ∧ p % 4 = 1),
    ((Real.log (p : ℝ) * Real.cos (8 * (k : ℝ) * primeAngle p) : ℝ) : ℂ) * χ (p : ZMod q)

/-- Vertical integral bound on `Re(s) = 55 / 100` for `x = N ≥ 4` and `h = N^(55/100)`. -/
lemma norm_vertical_55_le {q k N : ℕ} [NeZero q] (hk : 1 ≤ k) (hN : 4 ≤ N)
    (χ : DirichletCharacter ℂ q) {G : ℂ → ℂ}
    (hGan : AnalyticOnNhd ℂ G {s : ℂ | 1 / 2 < s.re})
    (hGexp : ∀ s : ℂ, 1 / 2 < s.re →
      gGrossenLFunctionM (liftDirichletToGaussian q χ) (8 * (k : ℤ)) s = Complex.exp (G s))
    (hGeq : ∀ s : ℂ, 1 < s.re →
      G s = LSeries (gGrossenLogCoeffM (liftDirichletToGaussian q χ) (8 * (k : ℤ))) s) :
    ‖∫ t : ℝ, (-deriv G (((55 / 100 : ℝ) : ℂ) + (t : ℂ) * I)) *
      SmoothPerron.kernel (N : ℝ) (Real.rpow (N : ℝ) (55 / 100 : ℝ)) (((55 / 100 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      6 * 10 ^ 7 * Real.rpow (N : ℝ) (55 / 100 : ℝ) * (Real.log (2 * (q : ℝ) * (k : ℝ) * (N : ℝ))) ^ 2 := by
  set x : ℝ := (N : ℝ)
  set h : ℝ := Real.rpow x (55 / 100 : ℝ)
  set B : ℝ := 2 * (q : ℝ) * (k : ℝ) * x
  set M : ℝ := x / h
  have hx4 : (4 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast hN
  have hx_pos : 0 < x := by linarith
  have hh_pos : 0 < h := Real.rpow_pos_of_pos hx_pos _
  have hh_le_x : h ≤ x := by
    calc h = Real.rpow x (55 / 100 : ℝ) := rfl
      _ ≤ Real.rpow x (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = x := Real.rpow_one x
  have hh_ge1 : 1 ≤ h := Real.one_le_rpow (by linarith) (by norm_num)
  have hM_ge1 : 1 ≤ M := (one_le_div hh_pos).mpr hh_le_x
  have hM_pos : 0 < M := by linarith
  have hM_le_x : M ≤ x := div_le_self hx_pos.le hh_ge1
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.one_le
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hqk1 : (1 : ℝ) ≤ (q : ℝ) * (k : ℝ) := by nlinarith
  have hB8 : 8 ≤ B := by dsimp only [B]; nlinarith
  have hlogB1 : 1 ≤ Real.log B := by
    have he8 : Real.exp 1 ≤ 8 := by have := Real.exp_one_lt_d9; linarith
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (he8.trans hB8)
  have hxh55 : (x + h) ^ (55 / 100 : ℝ) ≤ 2 * h := by
    have h1 : x + h ≤ 2 * x := by linarith
    calc (x + h) ^ (55 / 100 : ℝ)
        ≤ (2 * x) ^ (55 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = (2 : ℝ) ^ (55 / 100 : ℝ) * h := Real.mul_rpow (by norm_num) hx_pos.le
      _ ≤ (2 : ℝ) ^ (1 : ℝ) * h :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) hh_pos.le
      _ = 2 * h := by rw [Real.rpow_one]
  have hxh155 : (x + h) ^ (55 / 100 + 1 : ℝ) + x ^ (55 / 100 + 1 : ℝ) ≤ 8 * (x * h) := by
    have h1 : x + h ≤ 2 * x := by linarith
    have hxh_eq : x ^ (55 / 100 + 1 : ℝ) = x * h := by
      rw [Real.rpow_add hx_pos, Real.rpow_one]
      change Real.rpow x (55 / 100 : ℝ) * x = x * Real.rpow x (55 / 100 : ℝ)
      ring
    have h2 : (x + h) ^ (55 / 100 + 1 : ℝ) ≤ 4 * (x * h) := by
      calc (x + h) ^ (55 / 100 + 1 : ℝ)
          ≤ (2 * x) ^ (55 / 100 + 1 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = (2 : ℝ) ^ (55 / 100 + 1 : ℝ) * (x * h) := by
            rw [Real.mul_rpow (by norm_num) hx_pos.le, hxh_eq]
        _ ≤ (2 : ℝ) ^ (2 : ℝ) * (x * h) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) (by positivity)
        _ = 4 * (x * h) := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    linarith [hxh_eq, show (0 : ℝ) ≤ x * h by positivity]
  set f : ℝ → ℂ := fun t => (-deriv G (((55 / 100 : ℝ) : ℂ) + (t : ℂ) * I)) *
    SmoothPerron.kernel x h (((55 / 100 : ℝ) : ℂ) + (t : ℂ) * I)
  have hf_int : Integrable f :=
    integrable_vertical_deriv_mul_kernel hk χ hGan hGexp hGeq (by linarith) hh_pos le_rfl (by norm_num)
  -- Split `∫ f` over `Iio (-M)`, `Icc (-M) M`, `Ioi M`
  have huniv : (Set.univ : Set ℝ) = (Iio (-M) ∪ Icc (-M) M) ∪ Ioi M := by
    ext t; simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
    by_cases h1 : t < -M
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : t ≤ M
      · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
      · exact Or.inr (by linarith)
  have hsplit : ∫ t : ℝ, f t =
      ((∫ t in Iio (-M), f t) + (∫ t in Icc (-M) M, f t)) + (∫ t in Ioi M, f t) := by
    rw [← setIntegral_univ, huniv]
    rw [setIntegral_union (by
      rw [Set.disjoint_left]; intro t ht1 ht2
      have ht2' : M < t := ht2
      rcases ht1 with hlt | ⟨_, hle⟩
      · have : t < -M := hlt; linarith
      · linarith) measurableSet_Ioi
      (hf_int.integrableOn.union hf_int.integrableOn) hf_int.integrableOn]
    congr 1
    exact setIntegral_union (by
      rw [Set.disjoint_left]; intro t ht1 ht2
      have : t < -M := ht1; linarith [ht2.1])
      measurableSet_Icc hf_int.integrableOn hf_int.integrableOn
  -- Part A: Central integral on `Icc (-M) M`
  have hmid_bd : ‖∫ t in Icc (-M) M, f t‖ ≤ 13 * 10 ^ 6 * h * (Real.log B) ^ 2 := by
    have hpt : ∀ t ∈ Icc (-M) M,
        ‖f t‖ ≤ (6400000 * h * Real.log B) * (|t| + 1)⁻¹ := by
      intro t ht
      have ht_abs : |t| ≤ M := abs_le.mpr ht
      set s : ℂ := ((55 / 100 : ℝ) : ℂ) + (t : ℂ) * I
      have hs_re : s.re = 55 / 100 := by simp [s]
      have hs_im : s.im = t := by simp [s]
      have hd_bd := norm_deriv_log_le_strip hk χ hGan hGexp hGeq (s := s) (by linarith) (by linarith)
      rw [hs_im] at hd_bd
      have hlog_le : Real.log (2 * (q : ℝ) * (k : ℝ) * (|t| + 2)) ≤ 2 * Real.log B := by
        have h1 : |t| + 2 ≤ 2 * x := by linarith
        have h2 : 2 * (q : ℝ) * (k : ℝ) * (|t| + 2) ≤ B ^ (2 : ℕ) := by
          have : 2 * (q : ℝ) * (k : ℝ) * (|t| + 2) ≤ 2 * B := by
            dsimp only [B]
            have : 2 * (q : ℝ) * (k : ℝ) * (|t| + 2) ≤ 2 * (q : ℝ) * (k : ℝ) * (2 * x) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
            linarith
          nlinarith
        calc Real.log (2 * (q : ℝ) * (k : ℝ) * (|t| + 2))
            ≤ Real.log (B ^ (2 : ℕ)) := Real.log_le_log (by positivity) h2
          _ = 2 * Real.log B := by rw [Real.log_pow]; norm_num
      have hnorm_s : (|t| + 1) / 4 ≤ ‖s‖ := by
        have hsq : ((|t| + 1) / 4) ^ 2 ≤ ‖s‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, hs_re, hs_im]
          have : |t| ^ 2 = t ^ 2 := sq_abs t
          nlinarith [sq_nonneg (|t| - 1)]
        exact (sq_le_sq₀ (by positivity) (norm_nonneg s)).mp hsq
      have hk_bd : ‖SmoothPerron.kernel x h s‖ ≤ 8 * h * (|t| + 1)⁻¹ := by
        have h1 := SmoothPerron.norm_kernel_le hx_pos hh_pos (s := s) (by linarith)
        rw [hs_re] at h1
        calc ‖SmoothPerron.kernel x h s‖
            ≤ (x + h) ^ (55 / 100 : ℝ) / ‖s‖ := h1
          _ ≤ (2 * h) / ((|t| + 1) / 4) :=
              div_le_div₀ (by positivity) hxh55 (by positivity) hnorm_s
          _ = 8 * h * (|t| + 1)⁻¹ := by field_simp; ring
      calc ‖f t‖ = ‖deriv G s‖ * ‖SmoothPerron.kernel x h s‖ := by dsimp only [f]; rw [norm_mul, norm_neg]
        _ ≤ (400000 * (2 * Real.log B)) * (8 * h * (|t| + 1)⁻¹) :=
            mul_le_mul (hd_bd.trans (mul_le_mul_of_nonneg_left hlog_le (by norm_num)))
              hk_bd (norm_nonneg _) (by positivity)
        _ = (6400000 * h * Real.log B) * (|t| + 1)⁻¹ := by ring
    have hint_inv : IntegrableOn (fun t : ℝ => (|t| + 1)⁻¹) (Icc (-M) M) := by
      have hcont : Continuous (fun t : ℝ => (|t| + 1)⁻¹) :=
        (continuous_abs.add continuous_const).inv₀ fun t => show |t| + 1 ≠ 0 by linarith [abs_nonneg t]
      exact hcont.continuousOn.integrableOn_Icc
    have hint_val : (∫ t in Icc (-M) M, (|t| + 1)⁻¹) ≤ 2 * Real.log B := by
      have hIoc : (∫ t in Icc (-M) M, (|t| + 1)⁻¹) = ∫ t in (-M)..M, (|t| + 1)⁻¹ := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      rw [hIoc]
      have hsp : (∫ t in (-M)..M, (|t| + 1)⁻¹) =
          (∫ t in (-M)..(0 : ℝ), (|t| + 1)⁻¹) + (∫ t in (0 : ℝ)..M, (|t| + 1)⁻¹) := by
        have hc : Continuous (fun t : ℝ => (|t| + 1)⁻¹) :=
          (continuous_abs.add continuous_const).inv₀ fun t => show |t| + 1 ≠ 0 by linarith [abs_nonneg t]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
      have hpos_int : (∫ t in (0 : ℝ)..M, (|t| + 1)⁻¹) = Real.log (M + 1) := by
        have hcongr : ∫ t in (0 : ℝ)..M, (|t| + 1)⁻¹ = ∫ t in (0 : ℝ)..M, (t + 1)⁻¹ := by
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [uIcc_of_le hM_pos.le] at ht
          rw [abs_of_nonneg ht.1]
        rw [hcongr]
        have hderiv : ∀ t ∈ uIcc (0 : ℝ) M,
            HasDerivAt (fun u : ℝ => Real.log (u + 1)) (t + 1)⁻¹ t := by
          intro t ht
          rw [uIcc_of_le hM_pos.le] at ht
          have h1 : HasDerivAt (fun u : ℝ => u + 1) 1 t := (hasDerivAt_id t).add_const 1
          simpa using h1.log (by linarith [ht.1] : t + 1 ≠ 0)
        have hc2 : ContinuousOn (fun t : ℝ => (t + 1)⁻¹) (uIcc 0 M) := fun t ht => by
          rw [uIcc_of_le hM_pos.le] at ht
          exact ((continuousAt_id.add continuousAt_const).inv₀ (show t + 1 ≠ 0 by linarith [ht.1])).continuousWithinAt
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc2.intervalIntegrable)]
        simp
      have hneg_int : (∫ t in (-M)..(0 : ℝ), (|t| + 1)⁻¹) = ∫ t in (0 : ℝ)..M, (|t| + 1)⁻¹ := by
        have hcomp := intervalIntegral.integral_comp_neg (f := fun t : ℝ => (|t| + 1)⁻¹) (a := (0 : ℝ)) (b := M)
        simpa [abs_neg] using hcomp.symm
      rw [hsp, hneg_int, hpos_int]
      have hM1 : M + 1 ≤ B := by dsimp only [B]; nlinarith only [hM_le_x, hqk1, hx4]
      linarith [Real.log_le_log (by linarith) hM1]
    calc ‖∫ t in Icc (-M) M, f t‖
        ≤ ∫ t in Icc (-M) M, ‖f t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Icc (-M) M, (6400000 * h * Real.log B) * (|t| + 1)⁻¹ :=
          setIntegral_mono_on hf_int.norm.integrableOn (hint_inv.const_mul _) measurableSet_Icc hpt
      _ = (6400000 * h * Real.log B) * ∫ t in Icc (-M) M, (|t| + 1)⁻¹ := integral_const_mul _ _
      _ ≤ (6400000 * h * Real.log B) * (2 * Real.log B) :=
          mul_le_mul_of_nonneg_left hint_val (by positivity)
      _ ≤ 13 * 10 ^ 6 * h * (Real.log B) ^ 2 := by nlinarith only [sq_nonneg (Real.log B), hh_pos]
  -- Part B: Tail bound valid for both `t > M` and `t < -M`
  have htail_pt : ∀ t : ℝ, M < |t| →
      ‖f t‖ ≤ (6400000 * x * Real.log B) * |t| ^ (-2 : ℝ) +
        (6400000 * x * M ^ (-(1 / 2 : ℝ))) * |t| ^ (-(3 / 2 : ℝ)) := by
    intro t ht
    have ht_pos : 0 < |t| := lt_trans hM_pos ht
    set s : ℂ := ((55 / 100 : ℝ) : ℂ) + (t : ℂ) * I
    have hs_re : s.re = 55 / 100 := by simp [s]
    have hs_im : s.im = t := by simp [s]
    have hd_bd := norm_deriv_log_le_strip hk χ hGan hGexp hGeq (s := s) (by linarith) (by linarith)
    rw [hs_im] at hd_bd
    have hlog_bd : Real.log (2 * (q : ℝ) * (k : ℝ) * (|t| + 2)) ≤
        2 * Real.log B + 2 * (M ^ (-(1 / 2 : ℝ)) * |t| ^ (1 / 2 : ℝ)) := by
      have h1 : |t| + 2 ≤ 3 * |t| := by linarith
      have h2 : 2 * (q : ℝ) * (k : ℝ) * (|t| + 2) ≤ (6 * (q : ℝ) * (k : ℝ) * M) * (|t| / M) := by
        have hMne : M ≠ 0 := hM_pos.ne'
        have : (6 * (q : ℝ) * (k : ℝ) * M) * (|t| / M) = 2 * (q : ℝ) * (k : ℝ) * (3 * |t|) := by
          field_simp [hMne]; ring
        rw [this]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have h6_le : 6 * (q : ℝ) * (k : ℝ) * M ≤ B ^ (2 : ℕ) := by
        have : 6 * (q : ℝ) * (k : ℝ) * M ≤ 3 * B := by
          dsimp only [B]
          have : 6 * (q : ℝ) * (k : ℝ) * M ≤ 6 * (q : ℝ) * (k : ℝ) * x :=
            mul_le_mul_of_nonneg_left hM_le_x (by positivity)
          linarith
        nlinarith only [hB8, this]
      have hlog1 : Real.log (6 * (q : ℝ) * (k : ℝ) * M) ≤ 2 * Real.log B := by
        calc Real.log (6 * (q : ℝ) * (k : ℝ) * M)
            ≤ Real.log (B ^ (2 : ℕ)) := Real.log_le_log (by positivity) h6_le
          _ = 2 * Real.log B := by rw [Real.log_pow]; norm_num
      have hlog2 : Real.log (|t| / M) ≤ 2 * (M ^ (-(1 / 2 : ℝ)) * |t| ^ (1 / 2 : ℝ)) := by
        calc Real.log (|t| / M)
            ≤ 2 * Real.sqrt (|t| / M) := log_le_two_sqrt (div_pos ht_pos hM_pos)
          _ = 2 * (|t| / M) ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow]
          _ = 2 * (M ^ (-(1 / 2 : ℝ)) * |t| ^ (1 / 2 : ℝ)) := by
              rw [Real.div_rpow ht_pos.le hM_pos.le, Real.rpow_neg hM_pos.le, div_eq_mul_inv]; ring
      calc Real.log (2 * (q : ℝ) * (k : ℝ) * (|t| + 2))
          ≤ Real.log ((6 * (q : ℝ) * (k : ℝ) * M) * (|t| / M)) := Real.log_le_log (by positivity) h2
        _ = Real.log (6 * (q : ℝ) * (k : ℝ) * M) + Real.log (|t| / M) :=
            Real.log_mul (by positivity) (div_pos ht_pos hM_pos).ne'
        _ ≤ 2 * Real.log B + 2 * (M ^ (-(1 / 2 : ℝ)) * |t| ^ (1 / 2 : ℝ)) := add_le_add hlog1 hlog2
    have hk_bd : ‖SmoothPerron.kernel x h s‖ ≤ 8 * x * |t| ^ (-2 : ℝ) := by
      have h1 := SmoothPerron.norm_kernel_le_tail hx_pos hh_pos (s := s)
      rw [hs_re] at h1
      have hn1 : |t| ≤ ‖s‖ := by rw [← hs_im]; exact Complex.abs_im_le_norm s
      have hn2 : |t| ≤ ‖s + 1‖ := by
        have : (s + 1).im = t := by simp [s]
        rw [← this]; exact Complex.abs_im_le_norm (s + 1)
      have hden : h * |t| ^ 2 ≤ h * ‖s‖ * ‖s + 1‖ := by
        have h1 : |t| * |t| ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul hn1 hn2 ht_pos.le (norm_nonneg _)
        rw [sq, mul_assoc]
        exact mul_le_mul_of_nonneg_left h1 hh_pos.le
      have hpow2 : |t| ^ (-2 : ℝ) = (|t| ^ 2)⁻¹ := by
        rw [Real.rpow_neg ht_pos.le, Real.rpow_two]
      calc ‖SmoothPerron.kernel x h s‖
          ≤ ((x + h) ^ (55 / 100 + 1 : ℝ) + x ^ (55 / 100 + 1 : ℝ)) / (h * ‖s‖ * ‖s + 1‖) := h1
        _ ≤ (8 * (x * h)) / (h * ‖s‖ * ‖s + 1‖) :=
            div_le_div_of_nonneg_right hxh155 (by positivity)
        _ ≤ (8 * (x * h)) / (h * |t| ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = 8 * x * |t| ^ (-2 : ℝ) := by rw [hpow2]; field_simp [hh_pos.ne']
    have hrpow_mul : |t| ^ (1 / 2 : ℝ) * |t| ^ (-2 : ℝ) = |t| ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_add ht_pos]; norm_num
    calc ‖f t‖ = ‖deriv G s‖ * ‖SmoothPerron.kernel x h s‖ := by dsimp only [f]; rw [norm_mul, norm_neg]
      _ ≤ (400000 * (2 * Real.log B + 2 * (M ^ (-(1 / 2 : ℝ)) * |t| ^ (1 / 2 : ℝ)))) *
          (8 * x * |t| ^ (-2 : ℝ)) :=
          mul_le_mul (hd_bd.trans (mul_le_mul_of_nonneg_left hlog_bd (by norm_num)))
            hk_bd (norm_nonneg _) (by positivity)
      _ = (6400000 * x * Real.log B) * |t| ^ (-2 : ℝ) +
          (6400000 * x * M ^ (-(1 / 2 : ℝ))) * (|t| ^ (1 / 2 : ℝ) * |t| ^ (-2 : ℝ)) := by ring
      _ = (6400000 * x * Real.log B) * |t| ^ (-2 : ℝ) +
          (6400000 * x * M ^ (-(1 / 2 : ℝ))) * |t| ^ (-(3 / 2 : ℝ)) := by rw [hrpow_mul]
  -- Evaluate the dominating tail integral on `Ioi M`
  have hdom_int_pos :
      ∫ t in Ioi M, ((6400000 * x * Real.log B) * t ^ (-2 : ℝ) +
        (6400000 * x * M ^ (-(1 / 2 : ℝ))) * t ^ (-(3 / 2 : ℝ))) ≤
      2 * 10 ^ 7 * h * Real.log B := by
    have hi1 : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi M) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hM_pos
    have hi2 : IntegrableOn (fun t : ℝ => t ^ (-(3 / 2 : ℝ))) (Ioi M) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hM_pos
    rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hM_pos,
      integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hM_pos]
    have hM1 : -M ^ (-2 + 1 : ℝ) / (-2 + 1 : ℝ) = M⁻¹ := by
      norm_num; rw [Real.rpow_neg_one]
    have hM2 : -M ^ (-(3 / 2 : ℝ) + 1) / (-(3 / 2 : ℝ) + 1) = 2 * M ^ (-(1 / 2 : ℝ)) := by
      have h1 : -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) := by norm_num
      rw [h1]; ring
    have hMM : M ^ (-(1 / 2 : ℝ)) * M ^ (-(1 / 2 : ℝ)) = M⁻¹ := by
      rw [← Real.rpow_add hM_pos, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    have hxM : x * M⁻¹ = h := by dsimp only [M]; field_simp [hx_pos.ne', hh_pos.ne']
    rw [hM1, hM2]
    have heq : (6400000 * x * Real.log B) * M⁻¹ +
        (6400000 * x * M ^ (-(1 / 2 : ℝ))) * (2 * M ^ (-(1 / 2 : ℝ))) =
        6400000 * h * Real.log B + 12800000 * h := by
      calc (6400000 * x * Real.log B) * M⁻¹ +
            (6400000 * x * M ^ (-(1 / 2 : ℝ))) * (2 * M ^ (-(1 / 2 : ℝ)))
          = 6400000 * (x * M⁻¹) * Real.log B +
            12800000 * (x * (M ^ (-(1 / 2 : ℝ)) * M ^ (-(1 / 2 : ℝ)))) := by ring
        _ = 6400000 * h * Real.log B + 12800000 * h := by rw [hMM, hxM]
    rw [heq]
    nlinarith only [hlogB1, hh_pos]
  have hpos_tail : ‖∫ t in Ioi M, f t‖ ≤ 2 * 10 ^ 7 * h * Real.log B := by
    have hi_dom : IntegrableOn (fun t : ℝ => (6400000 * x * Real.log B) * t ^ (-2 : ℝ) +
        (6400000 * x * M ^ (-(1 / 2 : ℝ))) * t ^ (-(3 / 2 : ℝ))) (Ioi M) :=
      ((integrableOn_Ioi_rpow_of_lt (by norm_num) hM_pos).const_mul _).add
        ((integrableOn_Ioi_rpow_of_lt (by norm_num) hM_pos).const_mul _)
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hf_int.norm.integrableOn
      hi_dom measurableSet_Ioi fun t ht => ?_).trans hdom_int_pos)
    have htp : 0 < t := lt_trans hM_pos ht
    simpa [abs_of_pos htp] using htail_pt t (by rwa [abs_of_pos htp])
  have hneg_tail : ‖∫ t in Iio (-M), f t‖ ≤ 2 * 10 ^ 7 * h * Real.log B := by
    have hcomp : ∫ t in Iio (-M), ‖f t‖ = ∫ t in Ioi M, ‖f (-t)‖ := by
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding (fun t : ℝ => ‖f t‖) (Iio (-M))
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Iio (-M) = Ioi M := by ext t; simp
      rw [hpre] at hmp
      exact hmp.symm
    have hi_dom : IntegrableOn (fun t : ℝ => (6400000 * x * Real.log B) * t ^ (-2 : ℝ) +
        (6400000 * x * M ^ (-(1 / 2 : ℝ))) * t ^ (-(3 / 2 : ℝ))) (Ioi M) :=
      ((integrableOn_Ioi_rpow_of_lt (by norm_num) hM_pos).const_mul _).add
        ((integrableOn_Ioi_rpow_of_lt (by norm_num) hM_pos).const_mul _)
    have hf_neg_int : IntegrableOn (fun t : ℝ => ‖f (-t)‖) (Ioi M) := by
      have h1 := hf_int.norm.integrableOn (s := Iio (-M))
      have h2 := h1.comp_neg
      have hpre : -Iio (-M) = Ioi M := by ext t; simp
      rwa [hpre] at h2
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [hcomp]
    refine (setIntegral_mono_on hf_neg_int hi_dom measurableSet_Ioi fun t ht => ?_).trans hdom_int_pos
    have htp : 0 < t := lt_trans hM_pos ht
    simpa [abs_neg, abs_of_pos htp] using htail_pt (-t) (by rwa [abs_neg, abs_of_pos htp])
  have hlog_sq : Real.log B ≤ (Real.log B) ^ 2 := by nlinarith only [hlogB1]
  have htail_sq : 2 * 10 ^ 7 * h * Real.log B ≤ 2 * 10 ^ 7 * h * (Real.log B) ^ 2 :=
    mul_le_mul_of_nonneg_left hlog_sq (by positivity)
  have hnn_term : 0 ≤ h * (Real.log B) ^ 2 := by positivity
  change ‖∫ t : ℝ, f t‖ ≤ 6 * 10 ^ 7 * h * (Real.log B) ^ 2
  rw [hsplit]
  calc ‖((∫ t in Iio (-M), f t) + ∫ t in Icc (-M) M, f t) + ∫ t in Ioi M, f t‖
      ≤ ‖(∫ t in Iio (-M), f t) + ∫ t in Icc (-M) M, f t‖ + ‖∫ t in Ioi M, f t‖ := norm_add_le _ _
    _ ≤ (‖∫ t in Iio (-M), f t‖ + ‖∫ t in Icc (-M) M, f t‖) + ‖∫ t in Ioi M, f t‖ :=
        (add_le_add) (norm_add_le _ _) le_rfl
    _ ≤ 6 * 10 ^ 7 * h * (Real.log B) ^ 2 := by linarith only [hpos_tail, hneg_tail, htail_sq, hmid_bd, hnn_term]

/-- Prime-power remainder count: the number of `n ∈ [2, N]` of the form `p ^ r` with `p` prime
and `2 ≤ r` is at most `2 * √N * Real.log N`. -/
private lemma card_prime_pow_ge_two_le {N : ℕ} (hN : 4 ≤ N) :
    (((Finset.Icc 2 N).filter (fun n => ∃ p r : ℕ, p.Prime ∧ 2 ≤ r ∧ n = p ^ r)).card : ℝ) ≤
      2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  let S := (Finset.Icc 2 N).filter (fun n => ∃ p r : ℕ, p.Prime ∧ 2 ≤ r ∧ n = p ^ r)
  let B := Finset.Icc 1 (Nat.sqrt N) ×ˢ Finset.Icc 2 (Nat.log 2 N)
  have hsub : S ⊆ B.image (fun pr : ℕ × ℕ => pr.1 ^ pr.2) := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨_, hnN⟩, p, r, hp, hr, rfl⟩ := hn
    refine Finset.mem_image.mpr ⟨(p, r), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
    · refine Finset.mem_Icc.mpr ⟨hp.one_lt.le, Nat.le_sqrt.mpr ?_⟩
      have h1 : p ^ 2 ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr
      linarith [show p * p = p ^ 2 by ring]
    · refine Finset.mem_Icc.mpr ⟨hr, Nat.le_log_of_pow_le (by norm_num) ?_⟩
      exact (Nat.pow_le_pow_left hp.two_le r).trans hnN
  have hcard_le : S.card ≤ Nat.sqrt N * Nat.log 2 N := by
    calc S.card ≤ (B.image (fun pr : ℕ × ℕ => pr.1 ^ pr.2)).card := Finset.card_le_card hsub
      _ ≤ B.card := Finset.card_image_le
      _ = (Finset.Icc 1 (Nat.sqrt N)).card * (Finset.Icc 2 (Nat.log 2 N)).card := Finset.card_product _ _
      _ ≤ Nat.sqrt N * Nat.log 2 N := by
          have h1 : (Finset.Icc 1 (Nat.sqrt N)).card = Nat.sqrt N := by simp
          have h2 : (Finset.Icc 2 (Nat.log 2 N)).card ≤ Nat.log 2 N := by rw [Nat.card_Icc]; omega
          rw [h1]
          exact Nat.mul_le_mul_left _ h2
  have hsqrt_le : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast Nat.sqrt_le N
  have hlog2_le : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have he4 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h1 : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      rw [← Real.log_exp (1 / 2 : ℝ)]
      exact Real.log_le_log (Real.exp_pos _) he4
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
  have hcast : (S.card : ℝ) ≤ (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) := by exact_mod_cast hcard_le
  calc (S.card : ℝ) ≤ (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) := hcast
    _ ≤ Real.sqrt (N : ℝ) * (2 * Real.log (N : ℝ)) :=
        mul_le_mul hsqrt_le hlog2_le (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by ring

/-- **Main Perron Explicit Bound**: Given any holomorphic logarithm `G` of the Gaussian
Grössencharakter L-function on `Re(s) > 1/2`, the sharp split-prime sum up to `N ≥ 4`
satisfies `‖twistedHeckePrimeSum q k N χ‖ ≤ 10 ^ 8 * N ^ (55 / 100) * (Real.log (2 * q * k * N)) ^ 2`. -/
theorem norm_twistedHeckePrimeSum_le {q k N : ℕ} [NeZero q] (hk : 1 ≤ k) (hN : 4 ≤ N)
    (χ : DirichletCharacter ℂ q) {G : ℂ → ℂ}
    (hGan : AnalyticOnNhd ℂ G {s : ℂ | 1 / 2 < s.re})
    (hGexp : ∀ s : ℂ, 1 / 2 < s.re →
      gGrossenLFunctionM (liftDirichletToGaussian q χ) (8 * (k : ℤ)) s = Complex.exp (G s))
    (hGeq : ∀ s : ℂ, 1 < s.re →
      G s = LSeries (gGrossenLogCoeffM (liftDirichletToGaussian q χ) (8 * (k : ℤ))) s) :
    ‖twistedHeckePrimeSum q k N χ‖ ≤
      10 ^ 8 * Real.rpow (N : ℝ) (55 / 100 : ℝ) * (Real.log (2 * (q : ℝ) * (k : ℝ) * (N : ℝ))) ^ 2 := by
  have hd : (q : GaussianInt) ≠ 0 := natCast_gaussianInt_ne_zero q
  set x : ℝ := (N : ℝ)
  set h : ℝ := Real.rpow x (55 / 100 : ℝ)
  set B : ℝ := 2 * (q : ℝ) * (k : ℝ) * x
  set a : ℕ → ℂ := gGrossenPrimeCoeffM (liftDirichletToGaussian q χ) (8 * (k : ℤ))
  have hx4 : (4 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast hN
  have hx_pos : 0 < x := by linarith
  have hh_pos : 0 < h := Real.rpow_pos_of_pos hx_pos _
  have hh_le_x : h ≤ x := by
    calc h = Real.rpow x (55 / 100 : ℝ) := rfl
      _ ≤ Real.rpow x (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = x := Real.rpow_one x
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.one_le
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hqk1 : (1 : ℝ) ≤ (q : ℝ) * (k : ℝ) := by nlinarith
  have hB8 : 8 ≤ B := by dsimp only [B]; nlinarith
  have hlogB1 : 1 ≤ Real.log B := by
    have he8 : Real.exp 1 ≤ 8 := by have := Real.exp_one_lt_d9; linarith
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (he8.trans hB8)
  -- Step 1: Bound `‖∑ n ∈ range (N + 1), a n‖` via smoothed Perron + contour shift
  have hAbs2 : Summable (fun n : ℕ => ‖LSeries.term a (2 : ℂ) n‖) :=
    (LSeriesSummable_gGrossenPrimeCoeffM hd _ _ (by norm_num)).norm
  have hperron := SmoothPerron.cutoff_tsum_eq_vertical a (gGrossenPrimeCoeffM_zero _ _)
    hx_pos hh_pos (σ := 2) (by norm_num) hAbs2
  have hL_eq : ∀ t : ℝ, LSeries a ((2 : ℂ) + (t : ℂ) * I) = -deriv G ((2 : ℂ) + (t : ℂ) * I) := by
    intro t
    exact (neg_deriv_log_eq_LSeries_primeCoeff χ hGan hGexp (by simp : (1 : ℝ) < ((2 : ℂ) + (t : ℂ) * I).re)).symm
  have hshift := contour_shift_two_to_55 hk χ hGan hGexp hGeq (by linarith : (1 : ℝ) ≤ x) hh_pos
  have hsmooth_bd : ‖∑' n, a n * SmoothPerron.cutoff x h n‖ ≤ 6 * 10 ^ 7 * h * (Real.log B) ^ 2 := by
    rw [hperron]
    simp only [Complex.ofReal_ofNat, hL_eq]
    rw [hshift, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
    have hinv : 1 / (2 * Real.pi) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
    have hv := norm_vertical_55_le hk hN χ hGan hGexp hGeq
    calc (1 / (2 * Real.pi)) * ‖∫ t : ℝ, (-deriv G (((55 / 100 : ℝ) : ℂ) + (t : ℂ) * I)) *
          SmoothPerron.kernel x h (((55 / 100 : ℝ) : ℂ) + (t : ℂ) * I)‖
        ≤ 1 * (6 * 10 ^ 7 * h * (Real.log B) ^ 2) :=
          mul_le_mul hinv hv (norm_nonneg _) zero_le_one
      _ = 6 * 10 ^ 7 * h * (Real.log B) ^ 2 := one_mul _
  have hdiff_smooth : ‖(∑' n, a n * SmoothPerron.cutoff x h n) - ∑ n ∈ Finset.range (N + 1), a n‖ ≤
      h * (2 * Real.log B) := by
    refine SmoothPerron.norm_cutoff_sub_sharp a N hh_pos (by positivity) fun n hn => ?_
    by_cases hn0 : n = 0
    · subst hn0; simp [a, gGrossenPrimeCoeffM_zero]; positivity
    · have hn_le_B : (n : ℝ) ≤ B := by
        dsimp only [B]
        have : 2 * x ≤ 2 * (q : ℝ) * (k : ℝ) * x := by nlinarith
        linarith
      exact (norm_gGrossenPrimeCoeffM_le hd _ _ n).trans
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) hn_le_B) (by norm_num))
  have hsharp_a : ‖∑ n ∈ Finset.range (N + 1), a n‖ ≤ 7 * 10 ^ 7 * h * (Real.log B) ^ 2 := by
    have h1 : ‖∑ n ∈ Finset.range (N + 1), a n‖ ≤
        ‖∑' n, a n * SmoothPerron.cutoff x h n‖ +
        ‖(∑' n, a n * SmoothPerron.cutoff x h n) - ∑ n ∈ Finset.range (N + 1), a n‖ := by
      calc ‖∑ n ∈ Finset.range (N + 1), a n‖
          = ‖(∑' n, a n * SmoothPerron.cutoff x h n) -
              ((∑' n, a n * SmoothPerron.cutoff x h n) - ∑ n ∈ Finset.range (N + 1), a n)‖ := by
              congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    have hlog_sq : Real.log B ≤ (Real.log B) ^ 2 := by nlinarith
    nlinarith
  -- Step 2: Compare `∑ n ∈ range (N + 1), a n` with `2 * twistedHeckePrimeSum q k N χ`
  have ha_split : ∀ p : ℕ, p.Prime → p % 4 = 1 →
      a p = 2 * (((Real.log (p : ℝ) * Real.cos (8 * (k : ℝ) * primeAngle p) : ℝ) : ℂ) * χ (p : ZMod q)) := by
    intro p hp hmod
    have hp2 : ¬ p ≤ 1 := by have := hp.two_le; omega
    have hlog_ne : ((Real.log (p : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
    have hlog_eq := gGrossenLogCoeffM_lift_split_prime q χ k hp hmod
    unfold gGrossenLogCoeffM at hlog_eq
    rw [ite_eq_right hp2] at hlog_eq
    have ha_eq : a p = ((Real.log (p : ℝ) : ℝ) : ℂ) *
        (χ (p : ZMod q) * ((2 * Real.cos (8 * (k : ℝ) * primeAngle p) : ℝ) : ℂ)) := by
      dsimp only [a]
      rw [← hlog_eq]
      field_simp [hlog_ne]
    rw [ha_eq]
    push_cast; ring
  let P_split := (Finset.Icc 2 N).filter (fun p => p.Prime ∧ p % 4 = 1)
  let P_rem := (Finset.Icc 2 N).filter (fun n => ¬ (n.Prime ∧ n % 4 = 1))
  have hrange_eq : ∑ n ∈ Finset.range (N + 1), a n =
      (∑ p ∈ P_split, a p) + (∑ n ∈ P_rem, a n) := by
    have h01 : ∑ n ∈ Finset.range (N + 1), a n = ∑ n ∈ Finset.Icc 2 N, a n := by
      have hsub : Finset.Icc 2 N ⊆ Finset.range (N + 1) := fun n hn => by
        rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
      rw [← Finset.sum_subset hsub]
      intro n hn hnnot
      rw [Finset.mem_range] at hn; rw [Finset.mem_Icc] at hnnot
      have h01' : n = 0 ∨ n = 1 := by omega
      rcases h01' with rfl | rfl
      · exact gGrossenPrimeCoeffM_zero _ _
      · exact gGrossenPrimeCoeffM_one _ _
    rw [h01, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 N) (fun n => n.Prime ∧ n % 4 = 1)]
  have hsplit_eq : ∑ p ∈ P_split, a p = 2 * twistedHeckePrimeSum q k N χ := by
    unfold twistedHeckePrimeSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.mem_filter] at hp
    exact ha_split p hp.2.1 hp.2.2
  -- Bound `∑ n ∈ P_rem, a n`: only `n = 2` and prime powers `p^r (r ≥ 2)` can be nonzero!
  let P_pp := (Finset.Icc 2 N).filter (fun n => ∃ p r : ℕ, p.Prime ∧ 2 ≤ r ∧ n = p ^ r)
  have hrem_bd : ‖∑ n ∈ P_rem, a n‖ ≤ 10 * h * (Real.log B) ^ 2 := by
    have hsub_supp : ∀ n ∈ P_rem, a n ≠ 0 → n = 2 ∨ n ∈ P_pp := by
      intro n hn hne
      simp only [P_rem, Finset.mem_filter, Finset.mem_Icc] at hn
      have hn2 : 2 ≤ n := hn.1.1
      have hlog_ne0 : gGrossenLogCoeffM (liftDirichletToGaussian q χ) (8 * (k : ℤ)) n ≠ 0 := by
        unfold gGrossenLogCoeffM
        rw [ite_eq_right (by omega : ¬ n ≤ 1)]
        exact div_ne_zero hne (Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne')
      by_cases hnp : n.Prime
      · by_cases h2 : n = 2
        · exact Or.inl h2
        · exfalso
          exact hlog_ne0 (gGrossenLogCoeffM_inert_prime _ _ hnp h2 (fun h1 => hn.2 ⟨hnp, h1⟩))
      · right
        obtain ⟨p, r, hp, hr, rfl⟩ :=
          exists_prime_pow_ge_two_of_gGrossenLogCoeffM_ne_zero _ _ hn2 hnp hlog_ne0
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hn.1, p, r, hp, hr, rfl⟩
    have hsum_sub : ∑ n ∈ P_rem, a n = ∑ n ∈ P_rem.filter (fun n => n = 2 ∨ n ∈ P_pp), a n := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hn, hsub_supp n hn hne⟩)
    rw [hsum_sub]
    have hcard_tot : ((P_rem.filter (fun n => n = 2 ∨ n ∈ P_pp)).card : ℝ) ≤
        1 + 2 * Real.sqrt x * Real.log x := by
      have hsub2 : P_rem.filter (fun n => n = 2 ∨ n ∈ P_pp) ⊆ insert 2 P_pp := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_insert] at hn ⊢
        exact hn.2
      have hc : (P_rem.filter (fun n => n = 2 ∨ n ∈ P_pp)).card ≤ 1 + P_pp.card := by
        calc (P_rem.filter (fun n => n = 2 ∨ n ∈ P_pp)).card
            ≤ (insert 2 P_pp).card := Finset.card_le_card hsub2
          _ ≤ P_pp.card + 1 := Finset.card_insert_le _ _
          _ = 1 + P_pp.card := add_comm _ _
      have hcR : ((P_rem.filter (fun n => n = 2 ∨ n ∈ P_pp)).card : ℝ) ≤ 1 + (P_pp.card : ℝ) := by
        exact_mod_cast hc
      linarith [card_prime_pow_ge_two_le hN]
    have hterm_bd : ∀ n ∈ P_rem.filter (fun n => n = 2 ∨ n ∈ P_pp), ‖a n‖ ≤ 2 * Real.log B := by
      intro n hn
      simp only [P_rem, Finset.mem_filter, Finset.mem_Icc] at hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn_le_B : (n : ℝ) ≤ B := by
        have hnx : (n : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast hn.1.1.2
        dsimp only [B]; nlinarith
      exact (norm_gGrossenPrimeCoeffM_le hd _ _ n).trans
        (mul_le_mul_of_nonneg_left (Real.log_le_log hn_pos hn_le_B) (by norm_num))
    have hsqrt_le_h : Real.sqrt x ≤ h := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hlogx_le : Real.log x ≤ Real.log B := Real.log_le_log hx_pos (by dsimp only [B]; nlinarith)
    have hh_ge1 : 1 ≤ h := Real.one_le_rpow (by linarith) (by norm_num)
    calc ‖∑ n ∈ P_rem.filter (fun n => n = 2 ∨ n ∈ P_pp), a n‖
        ≤ ∑ n ∈ P_rem.filter (fun n => n = 2 ∨ n ∈ P_pp), ‖a n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ P_rem.filter (fun n => n = 2 ∨ n ∈ P_pp), (2 * Real.log B) :=
          Finset.sum_le_sum hterm_bd
      _ = ((P_rem.filter (fun n => n = 2 ∨ n ∈ P_pp)).card : ℝ) * (2 * Real.log B) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 + 2 * Real.sqrt x * Real.log x) * (2 * Real.log B) :=
          mul_le_mul_of_nonneg_right hcard_tot (by positivity)
      _ ≤ (h * Real.log B + 2 * h * Real.log B) * (2 * Real.log B) := by
          have h1 : 1 ≤ h * Real.log B := by nlinarith
          have h2 : 2 * Real.sqrt x * Real.log x ≤ 2 * h * Real.log B := by
            have := mul_le_mul hsqrt_le_h hlogx_le (Real.log_nonneg (by linarith)) hh_pos.le
            linarith
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 6 * h * (Real.log B) ^ 2 := by ring
      _ ≤ 10 * h * (Real.log B) ^ 2 := by nlinarith [sq_nonneg (Real.log B)]
  -- Step 3: Combine `2 * twistedHeckePrimeSum = (∑ a n) - (∑ P_rem, a n)`
  have h2_eq : 2 * twistedHeckePrimeSum q k N χ =
      (∑ n ∈ Finset.range (N + 1), a n) - ∑ n ∈ P_rem, a n := by
    rw [hrange_eq, hsplit_eq]; ring
  have h2_norm : 2 * ‖twistedHeckePrimeSum q k N χ‖ ≤ 8 * 10 ^ 7 * h * (Real.log B) ^ 2 := by
    calc 2 * ‖twistedHeckePrimeSum q k N χ‖
        = ‖(2 : ℂ) * twistedHeckePrimeSum q k N χ‖ := by rw [norm_mul, Complex.norm_ofNat]
      _ = ‖(∑ n ∈ Finset.range (N + 1), a n) - ∑ n ∈ P_rem, a n‖ := by rw [h2_eq]
      _ ≤ ‖∑ n ∈ Finset.range (N + 1), a n‖ + ‖∑ n ∈ P_rem, a n‖ := norm_sub_le _ _
      _ ≤ 7 * 10 ^ 7 * h * (Real.log B) ^ 2 + 10 * h * (Real.log B) ^ 2 := add_le_add hsharp_a hrem_bd
      _ ≤ 8 * 10 ^ 7 * h * (Real.log B) ^ 2 := by nlinarith [sq_nonneg (Real.log B)]
  nlinarith [sq_nonneg (Real.log B)]

end

end GaussianNormMinor
