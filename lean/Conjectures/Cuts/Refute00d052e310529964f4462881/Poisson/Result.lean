import Conjectures.Cuts.Refute00d052e310529964f4462881.Poisson.Samples
import Conjectures.TriangleLogSaving.Zd04.WaveMellin.Parameter

/- The j-th member carries the j-th derivative and a compensating power.
   Its logarithmic derivative uses only this member and the next one. -/
noncomputable section
open Real Set
namespace Mesh.Poisson

def arg (n : ℕ) (r : ℝ) : ℝ := ((n:ℝ)+1) * exp r

def rate (j : ℕ) : ℝ := 1/2 + (j:ℝ)

def term (g : ℝ → ℂ) (j n : ℕ) (r : ℝ) : ℝ :=
  exp (r/2) * ((iteratedDeriv j g (arg n r)).re * (arg n r)^j)

lemma arg_pos (n : ℕ) (r : ℝ) : 0 < arg n r := by
  unfold arg
  positivity

variable {g : ℝ → ℂ}

private lemma read_deriv (hg : SelfDual g) (j n : ℕ) (r : ℝ) :
    HasDerivAt (fun x : ℝ => (iteratedDeriv j g (arg n x)).re)
      ((iteratedDeriv (j+1) g (arg n r)).re * arg n r) r := by
  have hc := contDiff_infty.mp hg.smooth (j+1)
  rw [Nat.cast_succ] at hc
  have hd := (hc.differentiable_iteratedDeriv' j (arg n r)).hasDerivAt
  have he : HasDerivAt (arg n) (arg n r) r := by
    unfold arg
    simpa only [mul_one] using ((hasDerivAt_id' r).exp.const_mul ((n:ℝ)+1))
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (arg n r) hd
  rw [iteratedDeriv_succ]
  exact hr.comp (h := arg n) r he

private lemma power_deriv (j n : ℕ) (r : ℝ) :
    HasDerivAt (fun x : ℝ => (arg n x)^j) ((j:ℝ) * arg n r ^ j) r := by
  have he : (fun x : ℝ => (arg n x)^j) =
      fun x : ℝ => ((n:ℝ)+1)^j * exp ((j:ℝ)*x) := by
    funext x
    rw [arg, mul_pow, exp_nat_mul]
  rw [he]
  have h := (((hasDerivAt_id' r).const_mul (j:ℝ)).exp.const_mul (((n:ℝ)+1)^j))
  rw [mul_one, exp_nat_mul] at h
  unfold arg
  rw [mul_pow, mul_comm (j:ℝ), mul_assoc]
  exact h

lemma term_deriv (hg : SelfDual g) (j n : ℕ) (r : ℝ) :
    HasDerivAt (term g j n) (rate j * term g j n r + term g (j+1) n r) r := by
  have h := ((hasDerivAt_id' r).div_const 2).exp.fun_mul
    ((read_deriv hg j n r).fun_mul (power_deriv j n r))
  unfold term rate
  convert h using 1
  rw [pow_succ]
  ring

lemma term_bound (hg : SelfDual g) (j k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ r : ℝ,
      ‖term g j n r‖ ≤ invPower k n * (C * exp ((1/2 - (k:ℝ))*r)) := by
  obtain ⟨C, hC, hb⟩ := decay_bound hg j k
  refine ⟨C, hC, fun n r => ?_⟩
  rw [Real.norm_eq_abs, term, abs_mul, abs_mul, abs_exp, abs_pow,
    abs_of_pos (arg_pos n r)]
  refine (mul_le_mul_of_nonneg_left (hb _ (arg_pos n r)) (exp_pos _).le).trans_eq ?_
  rw [arg, mul_pow, invPower, show (1/2-(k:ℝ))*r = r/2 - (k:ℝ)*r by ring,
    exp_sub, exp_nat_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

lemma summable_term (hg : SelfDual g) (j : ℕ) (r : ℝ) :
    Summable (fun n : ℕ => term g j n r) := by
  obtain ⟨C, _, hb⟩ := term_bound hg j 2
  exact Summable.of_norm_bounded ((summable_invPower (by norm_num : 1 < 2)).mul_right _)
    (fun n => hb n r)

lemma term_local (hg : SelfDual g) (j : ℕ) (r : ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n : ℕ, ∀ x ∈ Ioo (r-1) (r+1), ‖term g j n x‖ ≤ u n := by
  obtain ⟨C, hC, hb⟩ := term_bound hg j 2
  refine ⟨_, (summable_invPower (by norm_num : 1 < 2)).mul_right
    (C * exp ((1/2 - ((2:ℕ):ℝ))*(r-1))), fun n x hx => (hb n x).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (exp_monotone ?_) hC.le) (invPower_pos _ _).le
  exact mul_le_mul_of_nonpos_left hx.1.le (by norm_num)

end Mesh.Poisson

end

noncomputable section
open Real Set
namespace Mesh.Poisson

def moment (g : ℝ → ℂ) (j : ℕ) (r : ℝ) : ℝ := ∑' n : ℕ, term g j n r

lemma logSum_eq (g : ℝ → ℂ) : logSum g = moment g 0 := by
  funext r
  simp only [logSum, sums, moment, term, iteratedDeriv_zero, arg, pow_zero, mul_one,
    tsum_mul_left]

variable {g : ℝ → ℂ}

lemma moment_deriv (hg : SelfDual g) (j : ℕ) (r : ℝ) :
    HasDerivAt (moment g j) (rate j * moment g j r + moment g (j+1) r) r := by
  obtain ⟨u, hu, hu'⟩ := term_local hg j r
  obtain ⟨v, hv, hv'⟩ := term_local hg (j+1) r
  have hr : r ∈ Ioo (r-1) (r+1) := ⟨by linarith, by linarith⟩
  have hs := summable_term hg j r
  have ht := summable_term hg (j+1) r
  unfold moment
  rw [← hs.tsum_mul_left, ← (hs.mul_left _).tsum_add ht]
  refine hasDerivAt_tsum_of_isPreconnected (g := term g j)
    (g' := fun n x => rate j * term g j n x + term g (j+1) n x)
    ((hu.mul_left ‖rate j‖).add hv) isOpen_Ioo isPreconnected_Ioo
    (fun n x _ => term_deriv hg j n x) ?_ hr hs hr
  intro n x hx
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hu' n x hx) (norm_nonneg _)) (hv' n x hx)

lemma deriv_moment (hg : SelfDual g) (j : ℕ) :
    deriv (moment g j) = fun r => rate j * moment g j r + moment g (j+1) r :=
  funext fun r => (moment_deriv hg j r).deriv

lemma moment_smooth (hg : SelfDual g) (l j : ℕ) : ContDiff ℝ l (moment g j) := by
  induction l generalizing j with
  | zero =>
    simpa using (show Continuous (moment g j) from
      continuous_iff_continuousAt.mpr fun r => (moment_deriv hg j r).continuousAt)
  | succ l ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, deriv_moment hg]
    exact ⟨fun r => (moment_deriv hg j r).differentiableAt, by simp,
      (contDiff_const.mul (ih j)).add (ih (j+1))⟩

lemma moment_bound (hg : SelfDual g) (j k : ℕ) (hk : 1 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ,
      |moment g j r| ≤ C * exp ((1/2 - (k:ℝ))*r) := by
  obtain ⟨C, hC, hb⟩ := term_bound hg j k
  have hs := summable_invPower hk
  have hp : 0 < ∑' n, invPower k n :=
    hs.tsum_pos (fun n => (invPower_pos k n).le) 0 (invPower_pos k 0)
  refine ⟨(∑' n, invPower k n) * C, mul_pos hp hC, fun r => ?_⟩
  rw [moment, ← Real.norm_eq_abs, mul_assoc, ← tsum_mul_right]
  have ht := (summable_term hg j r).norm
  exact (norm_tsum_le_tsum_norm ht).trans
    (ht.tsum_le_tsum (fun n => hb n r) (hs.mul_right _))

end Mesh.Poisson

end

noncomputable section
open Real HalfLog ZetaWindow
namespace Mesh.Poisson

variable {g : ℝ → ℂ}

private lemma moment_step (hg : SelfDual g) (l j : ℕ) (r : ℝ) :
    iteratedDeriv (l+1) (moment g j) r =
      rate j * iteratedDeriv l (moment g j) r + iteratedDeriv l (moment g (j+1)) r := by
  have ha : ContDiff ℝ l (fun x => rate j * moment g j x) :=
    contDiff_const.mul (moment_smooth hg l j)
  have hb := moment_smooth hg l (j+1)
  rw [iteratedDeriv_succ', deriv_moment hg,
    iteratedDeriv_fun_add ha.contDiffAt hb.contDiffAt, iteratedDeriv_const_mul_field]

private lemma iterated_bound (hg : SelfDual g) (k : ℕ) (hk : 1 < k) (l j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ,
      |iteratedDeriv l (moment g j) r| ≤ C * exp ((1/2 - (k:ℝ))*r) := by
  induction l generalizing j with
  | zero => simpa only [iteratedDeriv_zero] using moment_bound hg j k hk
  | succ l ih =>
    obtain ⟨A, hA, ha⟩ := ih j
    obtain ⟨B, hB, hb⟩ := ih (j+1)
    refine ⟨|rate j| * A + B, by positivity, fun r => ?_⟩
    rw [moment_step hg, add_mul, mul_assoc]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (ha r) (abs_nonneg _)) (hb r)

lemma logSum_bound (hg : SelfDual g) (hs : sym (logSum g)) (j : ℕ) (a : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, |iteratedDeriv j (logSum g) r| ≤ C * exp (-a*|r|) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (|a| + 1)
  have hk' : 1 < k := by
    have h : (1:ℝ) < k := by linarith [abs_nonneg a]
    exact_mod_cast h
  obtain ⟨C, hC, hb⟩ := iterated_bound hg k hk' j 0
  rw [← logSum_eq] at hb
  refine ⟨C, hC, fun r => ?_⟩
  have he : |iteratedDeriv j (logSum g) r| = |iteratedDeriv j (logSum g) (abs r)| := by
    rcases le_total 0 r with hr | hr
    · rw [abs_of_nonneg hr]
    rw [abs_of_nonpos hr]
    have h := iteratedDeriv_comp_neg j (logSum g) r
    rw [show (fun t => logSum g (-t)) = logSum g from funext hs, smul_eq_mul] at h
    simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using congrArg abs h
  rw [he]
  refine (hb |r|).trans (mul_le_mul_of_nonneg_left (exp_monotone ?_) hC.le)
  exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self a]) (abs_nonneg _)

lemma logSum_regular (hg : SelfDual g) (hs : sym (logSum g)) :
    reg (logSum g) ∧ rapid (logSum g) := by
  refine ⟨⟨fun k => ?_, fun j => ?_⟩, fun a => ?_⟩
  · rw [logSum_eq]
    exact moment_smooth hg k 0
  · simpa only [neg_one_mul] using logSum_bound hg hs j 1
  · simpa only [iteratedDeriv_zero] using logSum_bound hg hs 0 a

end Mesh.Poisson

end

/- Mellin integration in logarithmic coordinates. A compact strip strictly
   inside the right half-plane admits one two-sided exponential majorant. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology
namespace Mesh.Poisson

def density (g : ℝ → ℂ) (s : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (s*x) * (g (Real.exp x)).re

def transform (g : ℝ → ℂ) (s : ℂ) : ℂ := ∫ x : ℝ, density g s x

variable {g : ℝ → ℂ}

lemma density_cont (hg : SelfDual g) (s : ℂ) : Continuous (density g s) := by
  have hc := hg.smooth.continuous
  unfold density
  fun_prop

private lemma exp_bound (hg : SelfDual g) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, ∀ x : ℝ,
      ‖density g s x‖ ≤ C * Real.exp ((s.re - (k:ℝ))*x) := by
  obtain ⟨C, hC, hb⟩ := decay_bound hg 0 k
  refine ⟨C, hC, fun s x => ?_⟩
  have h := hb _ (Real.exp_pos x)
  rw [iteratedDeriv_zero, pow_zero, mul_one, ← Real.exp_nat_mul] at h
  rw [density, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq ?_
  rw [sub_mul, Real.exp_sub]
  ring

private lemma exp_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => Real.exp (-b*|x|)) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_comp_abs (f := fun x : ℝ => Real.exp (-b*x)),
    integral_exp_mul_Ioi (neg_neg_of_pos hb)]
  exact mul_ne_zero two_ne_zero
    (div_ne_zero (neg_ne_zero.mpr (Real.exp_ne_zero _)) (neg_ne_zero.mpr hb.ne'))

private lemma local_bound (hg : SelfDual g) {s : ℂ} (hs : 0 < s.re) :
    ∃ b : ℝ, 0 < b ∧ ∃ M : ℝ → ℝ, Integrable M ∧
      ∀ z ∈ ball s (2*b), ∀ x : ℝ, ‖density g z x‖ ≤ M x := by
  let b := s.re / 4
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (2*s.re)
  obtain ⟨A, hA, ha⟩ := exp_bound hg 0
  obtain ⟨B, hB, hc⟩ := exp_bound hg k
  refine ⟨b, hb, _, (exp_integrable hb).const_mul (A+B), fun z hz x => ?_⟩
  have hr := (Complex.abs_re_le_norm (z-s)).trans_lt (mem_ball_iff_norm.mp hz)
  rw [Complex.sub_re, abs_lt] at hr
  rcases le_total x 0 with hx | hx
  · refine (ha z x).trans (mul_le_mul (le_add_of_nonneg_right hB.le)
      (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity))
    rw [abs_of_nonpos hx, mul_neg, neg_mul, neg_neg, Nat.cast_zero, sub_zero]
    exact mul_le_mul_of_nonpos_right (by unfold b at *; linarith) hx
  · refine (hc z x).trans (mul_le_mul (le_add_of_nonneg_left hA.le)
      (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity))
    rw [abs_of_nonneg hx]
    exact mul_le_mul_of_nonneg_right (by unfold b at *; linarith) hx

lemma density_int (hg : SelfDual g) {s : ℂ} (hs : 0 < s.re) :
    Integrable (density g s) := by
  obtain ⟨b, hb, M, hi, h⟩ := local_bound hg hs
  exact hi.mono' (density_cont hg s).aestronglyMeasurable
    (ae_of_all _ (h s (mem_ball_self (by positivity))))

lemma transform_analytic (hg : SelfDual g) :
    AnalyticOnNhd ℂ (transform g) {s : ℂ | 0 < s.re} := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt continuous_const Complex.continuous_re)
  intro s hs
  obtain ⟨b, hb, M, hi, h⟩ := local_bound hg hs
  refine (HalfLog.WaveMellin.diff_integral (F := density g) hb hi
    (fun z _ => (density_cont hg z).aestronglyMeasurable) ?_).differentiableWithinAt
  refine ae_of_all _ fun x z hz => ⟨?_, h z hz x⟩
  unfold density
  fun_prop

end Mesh.Poisson

end

/- Translating the logarithmic coordinate produces each Dirichlet factor.
   The series of integral norms has exactly the same scalar majorant. -/
noncomputable section
open MeasureTheory ZetaWindow
namespace Mesh.Poisson

def factor (s : ℂ) (n : ℕ) : ℂ := 1 / ((n:ℂ)+1)^s

def shifted (g : ℝ → ℂ) (s : ℂ) (n : ℕ) (r : ℝ) : ℂ :=
  factor s n * density g s (r + Real.log ((n:ℝ)+1))

variable {s : ℂ} {g : ℝ → ℂ}

private lemma factor_sum (hs : 1 < s.re) : Summable (factor s) := by
  have h := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
  unfold factor
  simpa only [Nat.cast_add, Nat.cast_one] using h

private lemma shift_identity (g : ℝ → ℂ) (s : ℂ) (n : ℕ) (r : ℝ) :
    shifted g s n r = Complex.exp (s*r) * (g (((n:ℝ)+1) * Real.exp r)).re := by
  let a := (n:ℝ)+1
  have ha : 0 < a := by unfold a; positivity
  have hn : (n:ℂ)+1 = (a:ℂ) := by simp [a]
  have he : factor s n = Complex.exp (-((Real.log a : ℂ) * s)) := by
    rw [factor, hn, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
      ← Complex.ofReal_log ha.le, one_div, Complex.exp_neg]
  change factor s n * (Complex.exp (s*↑(r + Real.log a)) *
    (g (Real.exp (r + Real.log a))).re) = Complex.exp (s*r) * (g (a * Real.exp r)).re
  rw [he, Real.exp_add, Real.exp_log ha, mul_comm (Real.exp r), Complex.ofReal_add,
    ← mul_assoc, ← Complex.exp_add,
    show -((Real.log a : ℂ)*s) + s * ((r:ℂ) + Real.log a) = s*r by ring]

private lemma as_series (g : ℝ → ℂ) (s : ℂ) (r : ℝ) :
    Complex.exp ((s-1/2)*r) * logSum g r = ∑' n : ℕ, shifted g s n r := by
  rw [logSum, sums, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_div,
    Complex.ofReal_ofNat, ← mul_assoc, ← Complex.exp_add,
    show (s-1/2)*(r:ℂ) + (r:ℂ)/2 = s*r by ring,
    Complex.ofReal_tsum, ← tsum_mul_left]
  exact tsum_congr fun n => (shift_identity g s n r).symm

private lemma norm_series (g : ℝ → ℂ) (hs : 1 < s.re) :
    Summable (fun n : ℕ => ∫ r : ℝ, ‖shifted g s n r‖) := by
  have he (n : ℕ) : (∫ r : ℝ, ‖shifted g s n r‖) =
      ‖factor s n‖ * ∫ r : ℝ, ‖density g s r‖ := by
    simp_rw [shifted, norm_mul]
    rw [integral_const_mul, integral_add_right_eq_self (fun r => ‖density g s r‖)]
  simp_rw [he]
  exact (factor_sum hs).norm.mul_right _

lemma trans_eq (hg : SelfDual g) (hs : 1 < s.re) :
    trans (logSum g) s = riemannZeta s * transform g s := by
  have hi (n : ℕ) : Integrable (shifted g s n) :=
    ((density_int hg (zero_lt_one.trans hs)).comp_add_right (Real.log ((n:ℝ)+1))).const_mul _
  have he (n : ℕ) : (∫ r : ℝ, shifted g s n r) = factor s n * transform g s := by
    unfold shifted
    rw [integral_const_mul, integral_add_right_eq_self]
    rfl
  unfold ZetaWindow.trans
  simp_rw [as_series]
  rw [← integral_tsum_of_summable_integral_norm hi (norm_series g hs)]
  simp_rw [he]
  rw [tsum_mul_right, zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  rfl

end Mesh.Poisson

end

/- The Mellin factor is needed only in the right half-plane. All zeros
   of the completed function are there, so comparison of analytic orders
   gives the global entire quotient required by the rapid transform lemma. -/
noncomputable section
open Set Filter ZetaWindow
open scoped Topology
namespace Mesh.Poisson

private def product (g : ℝ → ℂ) (s : ℂ) := s * (s-1) * trans (logSum g) s

private def coeff (g : ℝ → ℂ) (s : ℂ) :=
  2 * (Complex.Gammaℝ s)⁻¹ * transform g s

variable {g : ℝ → ℂ}

private lemma product_diff (hd : Differentiable ℂ (trans (logSum g))) :
    Differentiable ℂ (product g) :=
  (differentiable_id.mul (differentiable_id.sub_const 1)).mul hd

private lemma coeff_analytic (hg : SelfDual g) {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ (coeff g) s := by
  have hi := Complex.differentiable_Gammaℝ_inv.analyticAt s
  have hm := transform_analytic hg s hs
  exact (analyticAt_const.mul hi).mul hm

private lemma product_eq (hg : SelfDual g) {s : ℂ} (hs : 1 < s.re) :
    product g s = coeff g s * xi s := by
  have h0 := Complex.ne_zero_of_re_pos (zero_lt_one.trans hs)
  have h1 : 1 - s ≠ 0 := sub_ne_zero.mpr (by
    intro he
    rw [← he, Complex.one_re] at hs
    exact lt_irrefl _ hs)
  have hG := Complex.Gammaℝ_ne_zero_of_re_pos (zero_lt_one.trans hs)
  rw [product, trans_eq hg hs, coeff, xi, riemannZeta_def_of_ne_zero h0,
    completedRiemannZeta_eq]
  field_simp
  ring

private lemma right_identity (hg : SelfDual g) (hd : Differentiable ℂ (trans (logSum g))) :
    EqOn (product g) (coeff g * xi) {s : ℂ | 0 < s.re} := by
  have ha : AnalyticOnNhd ℂ (product g) {s : ℂ | 0 < s.re} :=
    fun s _ => (product_diff hd).analyticAt s
  have hb : AnalyticOnNhd ℂ (coeff g * xi) {s : ℂ | 0 < s.re} :=
    fun s hs => (coeff_analytic hg hs).mul (xi_diff.analyticAt s)
  refine ha.eqOn_of_preconnected_of_eventuallyEq hb
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := (2:ℂ)) (by norm_num) ?_
  filter_upwards [Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (show 1 < (2:ℂ).re by norm_num))] with s hs
  exact product_eq hg hs

lemma logSum_quotient (hg : SelfDual g) (hd : Differentiable ℂ (trans (logSum g))) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ s : ℂ, s * (s-1) * trans (logSum g) s = F s * xi s := by
  have hfin (z : ℂ) : analyticOrderAt xi z ≠ ⊤ := by
    intro htop
    have he := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z xi_diff.analyticAt).mp htop
    exact xi_zero (congrFun he 0)
  apply (entire_quotient_iff_order (product_diff hd) xi_diff hfin).mpr
  intro s
  by_cases hz : xi s = 0
  · have hs : 0 < s.re := by
      by_contra! hn
      have hr : 1 ≤ (1-s).re := by simpa using hn
      exact xi_ne hr ((xi_sym s).trans hz)
    have he : product g =ᶠ[𝓝 s] coeff g * xi := by
      filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with w hw
      exact right_identity hg hd hw
    rw [analyticOrderAt_congr he, analyticOrderAt_mul (coeff_analytic hg hs) (xi_diff.analyticAt s)]
    exact le_add_self
  · rw [(xi_diff.analyticAt s).analyticOrderAt_eq_zero.mpr hz]
    exact bot_le

end Mesh.Poisson

end

section
open HalfLog
namespace Mesh

theorem kernel_of_selfDual {g : ℝ → ℂ} (hg : SelfDual g) (hz : g 0 = 0) :
    HalfLog.ker (logSum g) := by
  have hs := Poisson.logSum_sym hg hz
  obtain ⟨hr, hb⟩ := Poisson.logSum_regular hg hs
  have hc := (hr.1 0).continuous
  exact ⟨hs, hr, rapid_vanish hc hb (Poisson.logSum_quotient hg (rapid_diff hc hb))⟩

end Mesh

end
