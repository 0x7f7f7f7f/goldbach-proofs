import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.Goldbach.LiLiuRampFloor.Sieve.Characters
import Conjectures.Goldbach.LiLiuRampFloor.Spectrum.Poles
import Conjectures.Goldbach.LiLiuRampFloor.Spectrum.ExplicitFormula
import Conjectures.Goldbach.LiLiuRampFloor.Sieve.Prices
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Dirichlet

section

/-! Specialize the cubic-decay explicit formula to a translated quadratic
    B-spline. The real part of its transform on the critical line is
    cos(y*t) * sinc(s*t)^3, including t = 0. See WINDOWS.md. -/

noncomputable section
namespace CentralRamp.CompactMoment

open MeasureTheory Set Filter GoldbachR581 GoldbachR581.Triangular
open scoped Topology

def band (y s : ℝ) : ℝ → ℝ := difference (y+s) (2*s) (y-s) (2*s)

def weight (y s u : ℝ) : ℝ := (Real.exp (-u/2) / (2*s)) * band y s u

lemma band_continuous (y : ℝ) {s : ℝ} (hs : 0 < s) : Continuous (band y s) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  exact (difference_hasDerivAt (c := y+s) (c₀ := y-s)
    (show 0 < 2*s by positivity) (show 0 < 2*s by positivity) t).continuousAt

lemma weight_continuous (y : ℝ) {s : ℝ} (hs : 0 < s) : Continuous (weight y s) := by
  have hc : Continuous fun u : ℝ => Real.exp (-u/2) / (2*s) := by fun_prop
  exact hc.mul (band_continuous y hs)

lemma weight_support (y : ℝ) {s : ℝ} (hs : 0 < s) :
    tsupport (weight y s) ⊆ Icc (y-3*s) (y+3*s) := by
  have hb : tsupport (band y s) ⊆ Icc (y-3*s) (y+3*s) := by
    unfold band
    apply difference_tsupport (by positivity) (by positivity)
    · exact le_min (by linarith) (by linarith)
    · exact max_le (by linarith) (by linarith)
  exact (tsupport_mul_subset_right
    (f := fun u : ℝ => Real.exp (-u/2) / (2*s)) (g := band y s)).trans hb

lemma transform (y s : ℝ) (z : ℂ) :
    laplaceTransform (weight y s) z = laplace (band y s) (z - 1/2) / ↑(2*s) := by
  unfold laplaceTransform laplace
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards with t
  simp only [weight, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_exp,
    Complex.ofReal_neg, Complex.ofReal_ofNat]
  rw [show (z - 1/2) * (t : ℂ) = -(t : ℂ)/2 + z * (t : ℂ) by ring, Complex.exp_add]
  ring

lemma decay {y s : ℝ} (hs : 0 < s) (hy : 3*s < y) :
    HasLaplaceCubicDecay (weight y s) (y-3*s) (y+3*s) := by
  obtain ⟨C, hC, h⟩ := laplace_difference_cubic_decay
    (a := y-3*s) (b := y+3*s) (c := y+s) (c₀ := y-s)
    (show 0 < 2*s by positivity) (show 0 < 2*s by positivity)
    (le_min (by linarith) (by linarith)) (max_le (by linarith) (by linarith))
  refine ⟨C/(2*s), by positivity, fun z => ?_⟩
  have hre : (z - 1/2).re = z.re - 1/2 := by simp
  have him : (z - 1/2).im = z.im := by simp
  have hmax : max ((z - 1/2).re * (y-3*s)) ((z - 1/2).re * (y+3*s)) ≤
      max (z.re * (y-3*s)) (z.re * (y+3*s)) := by
    rw [hre]
    apply max_le_max
    · exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    · exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hbound := h (z - 1/2)
  rw [him] at hbound
  rw [transform, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2*s)]
  refine (div_le_div_of_nonneg_right hbound (by positivity : 0 ≤ 2*s)).trans ?_
  rw [div_right_comm, mul_div_right_comm C]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmax) (by positivity)) (by positivity)

theorem explicit_formula {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {s y : ℝ} (hs : 0 < s) (hy : 3*s < y) :
    mangoldtSum χ (weight y s) =
      (if q = 1 then laplaceTransform (weight y s) 1 else 0) -
      (∑' n, laplaceTransform (weight y s) (dirichletTrivialZero χ n)) -
      ∑' z, dirichletCriticalZeroTerm χ (laplaceTransform (weight y s)) z :=
  mangoldtSum_eq_full_zero_sums_of_cubic hχ (weight_continuous y hs) (weight_support y hs)
    (by linarith) (decay hs hy) (by linarith)

theorem abs_summable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s y : ℝ} (hs : 0 < s) (hy : 3*s < y) :
    Summable fun z => ‖dirichletCriticalZeroTerm χ (laplaceTransform (weight y s)) z‖ :=
  summable_norm_laplace_dirichletCriticalZero_of_cubic χ (decay hs hy)

private lemma transform_on_line_ne (y : ℝ) {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) :
    laplaceTransform (weight y s) (1/2 + (t : ℂ)*Complex.I) =
      Complex.exp (↑(y*t) * Complex.I) * ↑(Real.sinc (s*t)^3) := by
  let z := (t : ℂ) * Complex.I
  have htz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  have hsz : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hst : s*t ≠ 0 := mul_ne_zero hs.ne' ht
  have he : Complex.exp ((s : ℂ)*z) - Complex.exp (-(s : ℂ)*z) =
      2 * ↑(Real.sin (s*t)) * Complex.I := by
    rw [show (s : ℂ)*z = ↑(s*t) * Complex.I by dsimp [z]; push_cast; ring,
        show -(s : ℂ)*z = ↑(-(s*t)) * Complex.I by dsimp [z]; push_cast; ring,
        Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
        Complex.ofReal_neg]
    ring
  have hm : Triangular.mellin (2*s) z =
      ((2 * ↑(Real.sin (s*t)) * Complex.I) / (↑(2*s) * z)) ^ 2 := by
    unfold Triangular.mellin
    rw [show 2*s/2 = s by ring, Complex.ofReal_neg, he]
  have hb : Complex.exp (↑(y+s) * z) - Complex.exp (↑(y-s) * z) =
      Complex.exp (↑(y*t) * Complex.I) * (2 * ↑(Real.sin (s*t)) * Complex.I) := by
    rw [show ↑(y+s) * z = ↑(y*t)*Complex.I + (s : ℂ)*z by dsimp [z]; push_cast; ring,
        show ↑(y-s) * z = ↑(y*t)*Complex.I + -(s : ℂ)*z by dsimp [z]; push_cast; ring,
        Complex.exp_add, Complex.exp_add, ← mul_sub, he]
  rw [transform, add_sub_cancel_left, band, laplace_difference (z := z)
      (show 0 < 2*s by positivity) (show 0 < 2*s by positivity) htz,
      ← sub_mul, hb, hm, Real.sinc_of_ne_zero hst]
  dsimp [z]
  push_cast
  have ht' := Complex.ofReal_ne_zero.mpr ht
  field_simp [Complex.I_ne_zero] <;> ring

theorem transform_on_line (y t : ℝ) {s : ℝ} (hs : 0 < s) :
    laplaceTransform (weight y s) (1/2 + (t : ℂ)*Complex.I) =
      Complex.exp (↑(y*t) * Complex.I) * ↑(Real.sinc (s*t)^3) := by
  by_cases ht : t = 0
  · subst t
    have hcs : HasCompactSupport (weight y s) :=
      isCompact_Icc.of_isClosed_subset isClosed_closure (weight_support y hs)
    have hc := (differentiable_laplaceTransform (weight_continuous y hs) hcs).continuous
    have hf : Continuous fun r : ℝ =>
        laplaceTransform (weight y s) (1/2 + (r : ℂ)*Complex.I) :=
      hc.comp (show Continuous fun r : ℝ => (1/2 : ℂ) + (r : ℂ)*Complex.I by fun_prop)
    have hg : Continuous fun r : ℝ =>
        Complex.exp (↑(y*r) * Complex.I) * ↑(Real.sinc (s*r)^3) := by fun_prop
    refine tendsto_nhds_unique_of_eventuallyEq
      (hf.continuousWithinAt (x := 0) (s := {0}ᶜ))
      (hg.continuousWithinAt (x := 0) (s := {0}ᶜ)) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact transform_on_line_ne y hs (by simpa using hr)
  exact transform_on_line_ne y hs ht

theorem cosine_moment (y t : ℝ) {s : ℝ} (hs : 0 < s) :
    (laplaceTransform (weight y s) (1/2 + (t : ℂ)*Complex.I)).re =
      Real.cos (y*t) * Real.sinc (s*t)^3 := by
  rw [transform_on_line y t hs, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, mul_zero, sub_zero]

open ArithmeticFunction CentralRamp.Hybrid

variable {s y : ℝ} {q : ℕ} [NeZero q]

lemma weight_nonneg (hs : 0 < s) (y u : ℝ) : 0 ≤ weight y s u := by
  have hm : Antitone (Triangular.window (2*s)) := by
    have h : 0 < 2*s := by positivity
    apply antitone_of_deriv_nonpos (fun x => (hasDerivAt_window _ x h).differentiableAt)
    intro t
    rw [(hasDerivAt_window _ t h).deriv]
    exact neg_nonpos.mpr (le_max_left _ _)
  exact mul_nonneg (by positivity : 0 ≤ Real.exp (-u/2)/(2*s))
    (sub_nonneg.mpr (hm (show u-(y+s) ≤ u-(y-s) by linarith)))

lemma weight_center (y : ℝ) (hs : 0 < s) :
    weight y s y = Real.exp (-y/2) * (3/(8*s)) := by
  unfold weight band difference Triangular.window
  split_ifs <;> first | linarith | (field_simp; ring)

lemma weight_at_log (hs : 0 < s) {n : ℕ}
    (hnz : weight y s (Real.log n) ≠ 0) :
    y-3*s ≤ Real.log n ∧ Real.log n ≤ y+3*s :=
  weight_support y hs (subset_closure (Function.mem_support.mpr hnz))

lemma mangoldt_zero (χ : DirichletCharacter ℂ q) (hs : 0 < s)
    (hy : y+3*s < Real.log 2) : mangoldtSum χ (weight y s) = 0 := by
  unfold mangoldtSum
  refine Eq.trans (b := ∑' _n : ℕ, (0:ℂ)) (tsum_congr ?_) (by simp)
  intro n
  by_cases hn : 2 ≤ n
  · have hz : weight y s (Real.log n) = 0 := by
      by_contra h
      have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ n by exact_mod_cast hn)
      exact hy.not_ge (hl.trans (weight_at_log hs h).2)
    simp [hz]
  · have : n ≤ 1 := by omega
    interval_cases n <;> simp [vonMangoldt_apply_one]

/-- If exactly one integer can contribute, sum over primitive characters before
    taking the norm. This also works for a prime power such as 4. -/
theorem trace_at {m : ℕ} (hm : 2 ≤ m) (hs : 0 < s)
    (hlo : Real.log ((m:ℝ)-1) < Real.log m - 3*s)
    (hhi : Real.log m + 3*s < Real.log ((m:ℝ)+1)) (q : ℕ) [NeZero q] :
    ‖∑ χ ∈ prim q, mangoldtSum χ (weight (Real.log m) s)‖ ≤
      ((m:ℝ)-1) * vonMangoldt m * (Real.exp (-Real.log m/2) * (3/(8*s))) := by
  have he (χ : DirichletCharacter ℂ q) :
      mangoldtSum χ (weight (Real.log m) s) =
        χ m * (vonMangoldt m : ℂ) * (weight (Real.log m) s (Real.log m) : ℂ) := by
    refine tsum_eq_single m fun n hne => ?_
    by_cases hn : 2 ≤ n
    · have hz : weight (Real.log m) s (Real.log n) = 0 := by
        by_contra h
        obtain ⟨h₁, h₂⟩ := weight_at_log hs h
        rcases lt_or_gt_of_ne hne with hl | hr
        · have hlt : (n:ℝ)+1 ≤ m := by exact_mod_cast (show n+1 ≤ m from hl)
          have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
          exact hlo.not_ge (h₁.trans (Real.log_le_log hpos (by linarith)))
        · have hgt : (m:ℝ)+1 ≤ n := by exact_mod_cast (show m+1 ≤ n from hr)
          exact hhi.not_ge ((Real.log_le_log (by positivity) hgt).trans h₂)
      simp [hz]
    · have : n ≤ 1 := by omega
      interval_cases n <;> simp [vonMangoldt_apply_one]
  simp_rw [he, weight_center _ hs]
  rw [← Finset.sum_mul, ← Finset.sum_mul, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg,
    Real.norm_of_nonneg (by positivity : 0 ≤ Real.exp (-Real.log m/2)*(3/(8*s)))]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (norm_primitive_trace_le hm) vonMangoldt_nonneg) (by positivity)

theorem trace_two (q : ℕ) [NeZero q] (hs : 0 < s) (hu : s ≤ 0.135) :
    ‖∑ χ ∈ prim q, mangoldtSum χ (weight (Real.log 2) s)‖ ≤
      Real.log 2 * (Real.exp (-Real.log 2/2) * (3/(8*s))) := by
  have h := trace_at (m := 2) (by decide) hs
    (by norm_num; linarith [Real.log_two_gt_d9])
    (by norm_num; linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]) q
  rw [vonMangoldt_apply_prime Nat.prime_two] at h
  norm_num at h
  exact h

theorem trace_four (q : ℕ) [NeZero q] (hs : 0 < s) (hu : s ≤ 0.074) :
    ‖∑ χ ∈ prim q, mangoldtSum χ (weight (2*Real.log 2) s)‖ ≤
      3 * Real.log 2 * (Real.exp (-(2*Real.log 2)/2) * (3/(8*s))) := by
  have h4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  have h := trace_at (m := 4) (by decide) hs
    (by norm_num [h4]; linarith [h4, Real.log_three_lt_d9, Real.log_two_gt_d9])
    (by norm_num [h4]; linarith [h4, Real.log_two_lt_d9, Real.log_five_gt_d9]) q
  have hΛ : vonMangoldt 4 = Real.log 2 := by
    rw [show (4:ℕ) = 2^2 by decide, vonMangoldt_apply_pow (by decide),
      vonMangoldt_apply_prime Nat.prime_two, Nat.cast_ofNat]
  rw [hΛ] at h
  norm_num [h4] at h
  exact h

end CentralRamp.CompactMoment
end

end

section

/-! A three-point quadrature majorant for the real-pole side of the compact
    sinc-cubed windows. It has the same mass and second moment as the spline.
    The only parity loss per conductor is 1/4. -/
noncomputable section
namespace CentralRamp.CompactMoment
open GoldbachR581 GoldbachR581.Triangular CentralRamp.Hybrid
open Set MeasureTheory ArithmeticFunction
open scoped Classical

private lemma increasing_from_zero {f g : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ x : ℝ, HasDerivAt f (g x) x)
    (hg : ∀ x : ℝ, 0 ≤ x → 0 ≤ g x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
    intro y hy
    rw [(hd y).deriv]
    exact hg y (interior_subset hy)
  exact h0.ge.trans (hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx)

private lemma simpson {x : ℝ} (hx : 0 < x) :
    Real.sinh x / x ≤ (2 + Real.cosh x)/3 := by
  have h1 (t : ℝ) (ht : 0 ≤ t) : 0 ≤ t * Real.cosh t - Real.sinh t := by
    refine increasing_from_zero (f := fun u => u * Real.cosh u - Real.sinh u)
      (g := fun u => u * Real.sinh u) (by simp) ?_ (fun u hu => by positivity) ht
    intro u
    convert (((hasDerivAt_id' u).mul (Real.hasDerivAt_cosh u)).sub
      (Real.hasDerivAt_sinh u)) using 1
    ring
  have h2 (t : ℝ) (ht : 0 ≤ t) : 0 ≤ t * Real.sinh t - 2 * Real.cosh t + 2 := by
    refine increasing_from_zero (f := fun u => u * Real.sinh u - 2 * Real.cosh u + 2)
      (g := fun u => u * Real.cosh u - Real.sinh u) (by simp) ?_ h1 ht
    intro u
    convert ((((hasDerivAt_id' u).mul (Real.hasDerivAt_sinh u)).sub
      ((Real.hasDerivAt_cosh u).const_mul 2)).add_const 2) using 1
    ring
  have h3 : 0 ≤ x * (2 + Real.cosh x) - 3 * Real.sinh x := by
    refine increasing_from_zero (f := fun u => u * (2 + Real.cosh u) - 3 * Real.sinh u)
      (g := fun u => u * Real.sinh u - 2 * Real.cosh u + 2) (by simp) ?_ h2 hx.le
    intro u
    convert (((hasDerivAt_id' u).mul ((Real.hasDerivAt_cosh u).const_add 2)).sub
      ((Real.hasDerivAt_sinh u).const_mul 3)) using 1
    ring
  rw [div_le_iff₀ hx]
  linarith

theorem cubic_simpson {x : ℝ} (hx : 0 < x) :
    (Real.sinh x / x)^3 ≤ (8 + Real.cosh (3*x))/9 := by
  refine (pow_le_pow_left₀ (by positivity) (simpson hx) 3).trans ?_
  rw [Real.cosh_three_mul]
  linarith only [mul_nonneg (sq_nonneg (Real.cosh x-1))
    (by positivity : 0 ≤ 11 * Real.cosh x + 16)]

variable {s y : ℝ}

lemma transform_real (y : ℝ) (hs : 0 < s) {x : ℝ} (hx : x ≠ 0) :
    laplaceTransform (weight y s) (1/2 - (x : ℂ)) =
      ((Real.exp (-(x*y)) * (Real.sinh (s*x)/(s*x))^3 : ℝ) : ℂ) := by
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hm : Triangular.mellin (2*s) (-(x : ℂ)) = ((Real.sinh (s*x)/(s*x) : ℝ) : ℂ)^2 := by
    rw [Triangular.mellin, show 2*s/2 = s by ring, Real.sinh_eq]
    push_cast
    rw [show -(s : ℂ) * -(x : ℂ) = s * x by ring, mul_neg]
    field_simp
    ring
  have he : Complex.exp (((y+s : ℝ) : ℂ) * -(x : ℂ)) -
      Complex.exp (((y-s : ℝ) : ℂ) * -(x : ℂ)) =
      (Real.exp (-(x*y)) : ℂ) * (-2 * (Real.sinh (s*x) : ℂ)) := by
    rw [Real.sinh_eq]
    push_cast
    rw [show ((y : ℂ)+s)* -(x : ℂ) = -(x*y : ℂ) + -(s*x : ℂ) by ring,
        show ((y : ℂ)-s)* -(x : ℂ) = -(x*y : ℂ) + s*x by ring,
        Complex.exp_add, Complex.exp_add]
    ring
  rw [transform, sub_right_comm, sub_self, zero_sub, band, laplace_difference
    (show 0 < 2*s by positivity) (show 0 < 2*s by positivity) (neg_ne_zero.mpr hx'),
    ← sub_mul, he, hm]
  push_cast
  field_simp

/-- Values at the center and at the two extremes of the support. -/
def quad (y s : ℝ) (f : ℝ → ℝ) : ℝ :=
  (1/18) * (16 * f y + f (y - 3*s) + f (y + 3*s))

private lemma real_quad (y : ℝ) (hs : 0 < s) {x : ℝ} (hx : 0 < x) :
    ‖laplaceTransform (weight y s) (1/2 - (x : ℂ))‖ ≤
      quad y s (fun u => Real.exp (-(x*u))) := by
  rw [transform_real y hs hx.ne', Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (cubic_simpson (mul_pos hs hx)) (Real.exp_nonneg _)).trans
    (le_of_eq ?_)
  dsimp only [quad]
  rw [Real.cosh_eq, show -(x*(y-3*s)) = -(x*y)+3*(s*x) by ring,
    show -(x*(y+3*s)) = -(x*y)+-(3*(s*x)) by ring, Real.exp_add, Real.exp_add]
  ring

def ray (r u : ℝ) := Real.exp (-(r*u)) * (1 - Real.exp (-(2*u)))⁻¹

private lemma ray_hasSum (r : ℝ) {u : ℝ} (hu : 0 < u) :
    HasSum (fun n : ℕ => Real.exp (-((2*n+r)*u))) (ray r u) := by
  have hr : Real.exp (-(2*u)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h := (hasSum_geometric_of_lt_one (Real.exp_nonneg _) hr).mul_left (Real.exp (-(r*u)))
  refine h.congr_fun fun n => ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

lemma quad_hasSum {s y : ℝ} (hs : 0 < s) (hy : 3*s < y) (r : ℝ) :
    HasSum (fun n : ℕ => quad y s (fun u => Real.exp (-((2*n+r)*u)))) (quad y s (ray r)) :=
  ((((ray_hasSum r (by linarith : 0 < y)).mul_left 16).add
    (ray_hasSum r (by linarith : 0 < y-3*s))).add
    (ray_hasSum r (by linarith : 0 < y+3*s))).mul_left (1/18)

def parityR {q : ℕ} (χ : DirichletCharacter ℂ q) : ℝ :=
  if χ.Even then 1/2 else 3/2

variable {q : ℕ} [NeZero q]

theorem trivial_quad (χ : DirichletCharacter ℂ q) (hs : 0 < s) (hy : 3*s < y) :
    (∑' n, ‖laplaceTransform (weight y s) (dirichletTrivialZero χ n)‖) ≤
      quad y s (ray (parityR χ)) := by
  have hcs : HasCompactSupport (weight y s) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (weight_support y hs)
  have hsu := summable_norm_laplace_dirichletTrivialZero χ
    ((weight_continuous y hs).integrable_of_hasCompactSupport hcs)
    (subset_closure.trans ((weight_support y hs).trans Icc_subset_Ici_self))
    (by linarith : 0 < y - 3*s)
  have hb := quad_hasSum hs hy (parityR χ)
  refine (hsu.tsum_le_tsum (fun n => ?_) hb.summable).trans_eq hb.tsum_eq
  let r : ℝ := parityR χ
  let x := 2*(n:ℝ)+r+(if q = 1 then 2 else 0)
  have hr : 0 < r := by unfold r parityR; split <;> norm_num
  have hx : 2*(n:ℝ)+r ≤ x := by unfold x; split <;> linarith
  have hp : 0 < x := lt_of_lt_of_le (by positivity) hx
  have he : dirichletTrivialZero χ n = 1/2-(x:ℂ) := by
    by_cases hq : q = 1
    · subst q
      have hχ : χ.Even := map_one _
      simp only [dirichletTrivialZero, x, r, parityR, ite_true, hχ]
      push_cast
      ring
    · simp only [dirichletTrivialZero, x, r, parityR, ite_eq_right hq]
      split <;> push_cast <;> ring
  rw [he]
  refine (real_quad y hs hp).trans ?_
  have hm (u : ℝ) (hu : 0 < u) :
      Real.exp (-(x*u)) ≤ Real.exp (-((2*(n:ℝ)+parityR χ)*u)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hx hu.le))
  unfold quad
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (hm y (by linarith)) (by norm_num)) (hm _ (by linarith)))
    (hm _ (by linarith))) (by norm_num)

private lemma parity_eq {u : ℝ} (hu : 0 < u) :
    (ray (1/2) u + ray (3/2) u)/2 = 1 / (4 * Real.sinh (u/2)) ∧
    (ray (1/2) u - ray (3/2) u)/2 = 1 / (4 * Real.cosh (u/2)) := by
  let z := Real.exp (u/2)
  have hz : 1 < z := Real.one_lt_exp_iff.mpr (by positivity)
  have h₀ : 0 < z := by linarith
  have h₄ : 0 < z^4-1 := sub_pos.mpr (one_lt_pow₀ hz (by decide))
  have e1 : Real.exp (-(1/2*u)) = z⁻¹ := by
    rw [show (1/2:ℝ)*u = u/2 by ring, Real.exp_neg]
  have e3 : Real.exp (-(3/2*u)) = (z^3)⁻¹ := by
    rw [show (3/2:ℝ)*u = ((3:ℕ):ℝ)*(u/2) by norm_num <;> ring, Real.exp_neg, Real.exp_nat_mul]
  have e4 : Real.exp (-(2*u)) = (z^4)⁻¹ := by
    rw [show 2*u = ((4:ℕ):ℝ)*(u/2) by norm_num <;> ring, Real.exp_neg, Real.exp_nat_mul]
  have em : 0 < 1 - (z^4)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  have en : 0 < z - z⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hz]
  rw [ray, ray, e1, e3, e4, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  change ((z⁻¹ * (1 - (z^4)⁻¹)⁻¹ + (z^3)⁻¹ * (1 - (z^4)⁻¹)⁻¹) / 2 =
      1/(4*((z-z⁻¹)/2))) ∧
    ((z⁻¹ * (1 - (z^4)⁻¹)⁻¹ - (z^3)⁻¹ * (1 - (z^4)⁻¹)⁻¹) / 2 =
      1/(4*((z+z⁻¹)/2)))
  constructor
  · rw [eq_div_iff (by positivity)]
    field_simp
    <;> ring
  · rw [eq_div_iff (by positivity)]
    field_simp
    <;> ring

theorem ray_primitive (hq : Odd q) {u : ℝ} (hu : 0 < u) :
    (∑ χ ∈ prim q, ray (parityR χ) u) ≤ (prim q).card * (1/(2*u)) + 1/4 := by
  have hm : (moebius q : ℝ) ≤ 1 := (le_abs_self _).trans
    (by exact_mod_cast abs_moebius_le_one (n := q))
  have h := sum_primitive_parity hq (ray (1/2) u) (ray (3/2) u)
  rw [(parity_eq hu).1, (parity_eq hu).2] at h
  have hi (χ : DirichletCharacter ℂ q) :
      ray (parityR χ) u = if χ.Even then ray (1/2) u else ray (3/2) u := by
    unfold parityR
    split <;> rfl
  simp_rw [hi]
  rw [h]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    ((mul_le_of_le_one_left (by positivity) hm).trans ?_)
  · have hsh := Real.self_le_sinh_iff.mpr (by positivity : 0 ≤ u/2)
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.one_le_cosh (u/2)])

def trivialPrice (y s : ℝ) := 1/(2*y) * (1 + s^2/(y^2-9*s^2))

theorem trivial_price (hq : Odd q) (hs : 0 < s) (hy : 3*s < y) :
    (∑ χ ∈ prim q, ∑' n, ‖laplaceTransform (weight y s) (dirichletTrivialZero χ n)‖) ≤
      (prim q).card * trivialPrice y s + 1/4 := by
  have hy0 : 0 < y := by linarith
  have hl : 0 < y-3*s := by linarith
  have hr : 0 < y+3*s := by linarith
  refine (Finset.sum_le_sum (fun χ (_ : χ ∈ prim q) => trivial_quad χ hs hy)).trans ?_
  simp only [quad, ← Finset.mul_sum, Finset.sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (ray_primitive hq hy0) (by norm_num))
      (ray_primitive hq hl)) (ray_primitive hq hr)) (by norm_num)).trans (le_of_eq ?_)
  unfold trivialPrice
  rw [show y^2-9*s^2 = (y-3*s)*(y+3*s) by ring]
  field_simp
  <;> ring

end CentralRamp.CompactMoment
end

end

section

/-! Signed zero moments, summed over primitive characters at one conductor. -/
noncomputable section
namespace CentralRamp.CompactMoment

open GoldbachR581 GoldbachR581.Triangular CentralRamp.ZeroBridge
open CentralRamp.RealPoles CentralRamp.Hybrid
open scoped Classical

variable {q : ℕ} [NeZero q] {f g : ℝ → ℝ} {A B : ℝ}

/-- Real signed moments use exactly the multiplicities in the Gm critical sum. -/
def zeroAtom (χ : DirichletCharacter ℂ q) (f : ℝ → ℝ) (z : ℂ) : ℝ :=
  if 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 then
    (analyticOrderNatAt χ.LFunction z : ℝ) * f |z.im| else 0

def Block (q : ℕ) [NeZero q] (f : ℝ → ℝ) (B : ℝ) : Prop :=
  (∀ χ ∈ prim q, Summable (zeroAtom χ f)) ∧ (∑ χ ∈ prim q, ∑' z, zeroAtom χ f z) ≤ B

theorem Block.add (hf : Block q f A) (hg : Block q g B) :
    Block q (fun t => f t + g t) (A+B) := by
  have he (χ : DirichletCharacter ℂ q) :
      zeroAtom χ (fun t => f t + g t) = fun z => zeroAtom χ f z + zeroAtom χ g z := by
    funext z
    unfold zeroAtom
    split <;> simp [mul_add]
  constructor
  · intro χ hχ
    rw [he]
    exact (hf.1 χ hχ).add (hg.1 χ hχ)
  · refine le_trans ?_ (add_le_add hf.2 hg.2)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro χ hχ
    rw [he, (hf.1 χ hχ).tsum_add (hg.1 χ hχ)]

theorem Block.scale (hf : Block q f A) {c : ℝ} (hc : 0 ≤ c) :
    Block q (fun t => c * f t) (c*A) := by
  have he (χ : DirichletCharacter ℂ q) :
      zeroAtom χ (fun t => c * f t) = fun z => c * zeroAtom χ f z := by
    funext z
    unfold zeroAtom
    split <;> ring
  constructor
  · intro χ hχ
    rw [he]
    exact (hf.1 χ hχ).mul_left c
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hf.2 hc)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro χ _
    rw [he, tsum_mul_left]

theorem Block.convert (hf : Block q f A) (he : ∀ t, f t = g t) (hb : A ≤ B) :
    Block q g B := by
  rw [← funext he]
  exact ⟨hf.1,hf.2.trans hb⟩

/-- The interface for a Mellin transform or a difference of Mellin transforms. -/
theorem Block.abs_le (hf : Block q f B) {W : ℂ → ℂ} (hA : 0 ≤ A)
    (hW : ∀ z : ℂ, z.re = 1/2 → ‖W z‖ ≤ A * f |z.im|) :
    (∀ χ ∈ prim q, Summable (fun z => ‖dirichletCriticalZeroTerm χ W z‖)) ∧
    (∑ χ ∈ prim q, ∑' z, ‖dirichletCriticalZeroTerm χ W z‖) ≤ A*B := by
  have hpt (χ : DirichletCharacter ℂ q) (hχ : χ ∈ prim q) (z : ℂ) :
      ‖dirichletCriticalZeroTerm χ W z‖ ≤ A * zeroAtom χ f z := by
    rw [← weighted_eq_term, criticalWeighted, zeroAtom]
    split
    · rename_i hz
      rw [norm_mul, Complex.norm_natCast, mul_left_comm A]
      exact mul_le_mul_of_nonneg_left (hW _ (on_line (mem_prim.mp hχ) hz)) (Nat.cast_nonneg _)
    simp
  have hs (χ : DirichletCharacter ℂ q) (hχ : χ ∈ prim q) :
      Summable (fun z => ‖dirichletCriticalZeroTerm χ W z‖) :=
    ((hf.1 χ hχ).mul_left A).of_nonneg_of_le (fun _ => norm_nonneg _) (hpt χ hχ)
  refine ⟨hs, le_trans ?_ (mul_le_mul_of_nonneg_left hf.2 hA)⟩
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro χ hχ
  rw [← tsum_mul_left]
  exact (hs χ hχ).tsum_le_tsum (hpt χ hχ) ((hf.1 χ hχ).mul_left A)

theorem Block.norm_le (hf : Block q f B) {W : ℂ → ℂ} (hA : 0 ≤ A)
    (hW : ∀ z : ℂ, z.re = 1/2 → ‖W z‖ ≤ A * f |z.im|) :
    (∑ χ ∈ prim q, ‖∑' z, dirichletCriticalZeroTerm χ W z‖) ≤ A*B := by
  obtain ⟨hs,h⟩ := hf.abs_le hA hW
  exact (Finset.sum_le_sum fun χ hχ => norm_tsum_le_tsum_norm (hs χ hχ)).trans h

/-- Convert nonnegative Hadamard majorants to the same signed measure. -/
theorem of_finite (χ : DirichletCharacter ℂ q) (hf : FiniteBound χ f B)
    (hp : ∀ t, 0 ≤ f t) : Summable (zeroAtom χ f) ∧ (∑' z, zeroAtom χ f z) ≤ B := by
  have hn (z : ℂ) : 0 ≤ zeroAtom χ f z := by
    unfold zeroAtom
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (hp _)
    exact le_rfl
  have hS (S : Finset ℂ) : (∑ z ∈ S, zeroAtom χ f z) ≤ B := by
    let P := fun z : ℂ => 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0
    have h := hf (S.filter P) (fun z hz => (Finset.mem_filter.mp hz).2)
    rw [Finset.sum_filter] at h
    exact h
  exact ⟨summable_of_sum_le hn hS, Real.tsum_le_of_sum_le hn hS⟩

variable {y s : ℝ}

private theorem atom_moment {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (y : ℝ)
    (hs : 0 < s) (z : ℂ) :
    zeroAtom χ (fun t => -moment y s t) z =
      -(dirichletCriticalZeroTerm χ (laplaceTransform (weight y s)) z).re := by
  rw [zeroAtom, ← weighted_eq_term, criticalWeighted]
  split
  · rename_i hz
    have hline : z = 1/2 + (z.im:ℂ)*Complex.I := by
      apply Complex.ext <;> simp [on_line hχ hz]
    have hm : moment y s |z.im| = (laplaceTransform (weight y s) z).re := by
      conv => rhs; rw [hline, cosine_moment y _ hs]
      unfold moment
      rcases le_total 0 z.im with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, mul_neg, mul_neg, Real.cos_neg, Real.sinc_neg]
    rw [hm]
    simp [Complex.mul_re]
  simp

private theorem pole_main_nonneg (y : ℝ) (hs : 0 < s) :
    0 ≤ (laplaceTransform (weight y s) 1).re := by
  have h := transform_real y hs (by norm_num : (-1/2:ℝ) ≠ 0)
  rw [show (1/2:ℂ) - ((-1/2:ℝ):ℂ) = 1 by norm_num] at h
  rw [h, Complex.ofReal_re, show s*(-1/2) = -(s/2) by ring, Real.sinh_neg, neg_div_neg_eq]
  positivity

/-- The arithmetic term is traced before taking its norm, including q=1. -/
theorem negative_moment (hq : Odd q) (hs : 0 < s) (hy : 3*s < y)
    {c : ℝ} (hc : ‖∑ χ ∈ prim q, mangoldtSum χ (weight y s)‖ ≤ c) :
    Block q (fun t => -moment y s t) ((prim q).card * trivialPrice y s + 1/4 + c) := by
  have he (χ : DirichletCharacter ℂ q) (hχ : χ ∈ prim q) :
      Summable (zeroAtom χ (fun t => -moment y s t)) ∧
      (∑' z, zeroAtom χ (fun t => -moment y s t) z) ≤
        (∑' n, ‖laplaceTransform (weight y s) (dirichletTrivialZero χ n)‖) +
        (mangoldtSum χ (weight y s)).re := by
    have hp := mem_prim.mp hχ
    have hcs : HasCompactSupport (weight y s) :=
      isCompact_Icc.of_isClosed_subset isClosed_closure (weight_support y hs)
    have ht := summable_norm_laplace_dirichletTrivialZero χ
      ((weight_continuous y hs).integrable_of_hasCompactSupport hcs)
      (subset_closure.trans ((weight_support y hs).trans Set.Icc_subset_Ici_self))
      (by linarith : 0 < y - 3*s)
    have hw := (abs_summable χ hs hy).of_norm
    have ha := hw.map Complex.reCLM Complex.reCLM.continuous
    have eq := funext (atom_moment hp y hs)
    rw [eq]
    refine ⟨ha.neg, ?_⟩
    rw [tsum_neg, ← Complex.re_tsum hw, explicit_formula χ hp hs hy, Complex.sub_re,
      Complex.sub_re]
    have hnn : (0:ℝ) ≤ (if q = 1 then laplaceTransform (weight y s) 1 else 0).re := by
      split
      · exact pole_main_nonneg y hs
      exact le_rfl
    linarith only [hnn, (Complex.re_le_norm _).trans (norm_tsum_le_tsum_norm ht)]
  refine ⟨fun χ hχ => (he χ hχ).1, (Finset.sum_le_sum fun χ hχ => (he χ hχ).2).trans ?_⟩
  rw [Finset.sum_add_distrib, ← Complex.re_sum]
  exact add_le_add (trivial_price hq hs hy) ((Complex.re_le_norm _).trans hc)

/-- All the windows close to the origin have zero arithmetic cost. -/
theorem before_two (hq : Odd q) (hs : 0 < s) (hy : 3*s < y) (hu : y+3*s ≤ 0.693147) :
    Block q (fun t => -moment y s t) ((prim q).card * trivialPrice y s + 1/4) := by
  have hh : y+3*s < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hc : ‖∑ χ ∈ prim q, mangoldtSum χ (weight y s)‖ ≤ 0 := by
    simp [mangoldt_zero _ hs hh]
  simpa only [add_zero] using negative_moment hq hs hy hc

lemma trivial_mono {x y s : ℝ} (hs : 0 < s) (hx : 3*s < x) (hxy : x ≤ y) :
    trivialPrice y s ≤ trivialPrice x s := by
  have hxp : 0 < x := by linarith
  have hab : 0 < x^2-9*s^2 := by nlinarith [mul_pos (sub_pos.mpr hx) (by linarith : 0 < x+3*s)]
  have hle : x^2-9*s^2 ≤ y^2-9*s^2 := by gcongr
  have hby := hab.trans_le hle
  unfold trivialPrice
  exact mul_le_mul (one_div_le_one_div_of_le (by positivity) (by linarith))
    (add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) hab hle))
    (by positivity) (by positivity)

theorem at_two (hq : Odd q) (hs : 0 < s) (hu : s ≤ 0.135) :
    Block q (fun t => -moment (Real.log 2) s t)
      ((prim q).card * trivialPrice 0.693147 s + 1/4 +
        0.693148 * (0.708 * (3/(8*s)))) := by
  have hlo : 0.693147 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hhi : Real.log 2 ≤ 0.693148 := by linarith [Real.log_two_lt_d9]
  have hroot : Real.exp (-Real.log 2/2) ≤ 0.708 := by
    have hsq : Real.exp (-Real.log 2/2)^2 = (2:ℝ)⁻¹ := by
      rw [sq, ← Real.exp_add, show -Real.log 2/2 + -Real.log 2/2 = -Real.log 2 by ring,
        Real.exp_neg, Real.exp_log (by norm_num)]
    nlinarith
  refine (negative_moment hq hs (by linarith) (trace_two q hs hu)).convert (fun _ => rfl) ?_
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (trivial_mono hs (by linarith) hlo) (Nat.cast_nonneg _)) le_rfl) ?_
  gcongr

theorem at_four (hq : Odd q) (hs : 0 < s) (hu : s ≤ 0.074) :
    Block q (fun t => -moment (2*Real.log 2) s t)
      ((prim q).card * trivialPrice 1.386294 s + 1/4 +
        3 * 0.693148 * ((1/2) * (3/(8*s)))) := by
  have hlo : 1.386294 ≤ 2*Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hhi : Real.log 2 ≤ 0.693148 := by linarith [Real.log_two_lt_d9]
  refine (negative_moment hq hs (by linarith) (trace_four q hs hu)).convert (fun _ => rfl) ?_
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (trivial_mono hs (by linarith) hlo) (Nat.cast_nonneg _)) le_rfl) ?_
  rw [show -(2*Real.log 2)/2 = -Real.log 2 by ring, Real.exp_neg,
    Real.exp_log (by norm_num), ← one_div]
  gcongr

end CentralRamp.CompactMoment
end

end

section

/-! From a nonnegative rational majorant on squared ordinates to absolute
    convergence and a price for both zero series of a triangular window. -/

noncomputable section
namespace CentralRamp.RealPoles

open GoldbachR581 GoldbachR581.Triangular CentralRamp.ZeroBridge
open CentralRamp.Spectrum (small middle tail norm_of_polynomials)

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
variable {f : ℝ → ℝ} {A C T : ℝ}

/-- A positive support interval of arbitrary width. The price T is allowed
    to be exactly the geometric-series estimate on the last line. -/
theorem FiniteBound.tri_budget (hf : FiniteBound χ f C) (hχ : χ.IsPrimitive)
    {u v δ : ℝ} (huv : u ≤ v) (hδ : 0 < δ) (ha : 0 < u-δ)
    (hA : 0 ≤ A) (hW : ∀ z : ℂ, z.re = 1/2 →
      ‖laplaceTransform (tri u v δ) z‖ ≤ A * f |z.im|)
    (hT : (v+δ-(u-δ)) * (1-Real.exp (-2*(u-δ)))⁻¹ ≤ T) :
    ZeroBudget χ (tri u v δ) (A*C) T :=
  hf.zero_budget hχ ha (by linarith : u-δ ≤ v+δ) (tri_continuous u v hδ)
    (tri_support huv hδ) (norm_difference_le_one (c := v) (c₀ := u) hδ hδ) hA hW hT

theorem FiniteBound.thirds_budget (hf : FiniteBound χ f C) (hχ : χ.IsPrimitive)
    {X δ : ℝ} (hX : 128 ≤ X) (hδ : 0 < δ) (hd : δ ≤ 1/40)
    (hW : ∀ z : ℂ, z.re = 1/2 →
      ‖laplaceTransform (thirds X δ) z‖ ≤ Real.sqrt X * f |z.im|) :
    ZeroBudget χ (thirds X δ) (Real.sqrt X * C) 1 := by
  obtain ⟨huv, ha, hw⟩ := thirds_bounds hX hd
  refine hf.tri_budget hχ huv hδ (by linarith) (Real.sqrt_nonneg X) hW ?_
  have he : Real.exp (-2*(Real.log (X/3)-δ)) ≤ 1/4 := by
    rw [neg_mul, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (2*(Real.log (X/3)-δ))]
  rw [← div_eq_mul_inv, div_le_one (by linarith)]
  linarith

/-- Supply any three polynomial certificates, together with a finite cost
    for the rational shape at v = t². The cutoffs a,b are squared ordinates. -/
theorem thirds_of_polynomials (hχ : χ.IsPrimitive) {X d a b : ℝ}
    (hX : 128 ≤ X) (hd : 0 < d) (hu : d ≤ 1/40)
    {P : ℝ → ℝ} (hp : ∀ v, 0 ≤ v → 0 ≤ P v)
    (hl : ∀ v, 0 ≤ v → v ≤ a → small v * middle d v ^ 2 ≤ (v+1/4)^3 * P v ^ 2)
    (hm : ∀ v, a ≤ v → v ≤ b → 1.394^2 * middle d v ^ 2 ≤ (v+1/4)^3 * P v ^ 2)
    (ht : ∀ v, b ≤ v → 1.394^2 * tail d ^ 2 ≤ (v+1/4)^3 * P v ^ 2)
    (hf : FiniteBound χ (fun t => P (t^2)) C) :
    ZeroBudget χ (thirds X d) (Real.sqrt X * C) 1 :=
  hf.thirds_budget hχ hX hd hu
    (norm_of_polynomials (by linarith : 0 < X) hd (by linarith) hp hl hm ht)

/-- Convert a certificate for both zero series into the corresponding
    explicit-formula estimate with the principal contribution at q = 1. -/
theorem ZeroBudget.thirds_mangoldt {X d B : ℝ}
    (hb : ZeroBudget χ (thirds X d) B T) (hχ : χ.IsPrimitive)
    (hX : 128 ≤ X) (hd : 0 < d) (hu : d ≤ 1/40) :
    ‖mangoldtSum χ (thirds X d) -
      (if q = 1 then laplaceTransform (thirds X d) 1 else 0)‖ ≤ B + T := by
  obtain ⟨huv, ha, _⟩ := thirds_bounds hX hu
  exact hb.mangoldt hχ (tri_continuous _ _ hd) (tri_support huv hd)
    (by linarith) (tri_decay huv hd) (by linarith)

end CentralRamp.RealPoles
end

end

section

/-! The full middle-third certificate. The only GRH input is the theorem
    already in Main, via the two order/critical-line conversions. -/

noncomputable section
namespace CentralRamp.RealPoles

open GoldbachR581 CentralRamp.ZeroBridge
open CentralRamp.Spectrum (norm_shape)

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {X : ℝ}

/-- Both series are absolutely summable. The separate sums of term norms
    cost at most √X * threePrice q and 1 respectively. -/
theorem thirds_budget (hχ : χ.IsPrimitive) (hX : 128 ≤ X) :
    ZeroBudget χ (thirds X (1/200)) (Real.sqrt X * threePrice q) 1 :=
  (three_bound hχ).thirds_budget hχ hX (by norm_num) (by norm_num)
    (norm_shape (by linarith : 0 < X))

theorem thirds_abs_series (hχ : χ.IsPrimitive) (hX : 128 ≤ X) :
    (∑' z, ‖dirichletCriticalZeroTerm χ (laplaceTransform (thirds X (1/200))) z‖) +
    (∑' n, ‖laplaceTransform (thirds X (1/200)) (dirichletTrivialZero χ n)‖) ≤
      Real.sqrt X * threePrice q + 1 :=
  (thirds_budget hχ hX).abs_sum

theorem thirds_zero_series (hχ : χ.IsPrimitive) (hX : 128 ≤ X) :
    ‖∑' z, dirichletCriticalZeroTerm χ (laplaceTransform (thirds X (1/200))) z‖ +
    ‖∑' n, laplaceTransform (thirds X (1/200)) (dirichletTrivialZero χ n)‖ ≤
      Real.sqrt X * threePrice q + 1 :=
  (thirds_budget hχ hX).norm_sum

theorem thirds_uniform (hχ : χ.IsPrimitive) (hX : 128 ≤ X) :
    ‖mangoldtSum χ (thirds X (1/200)) -
      (if q = 1 then laplaceTransform (thirds X (1/200)) 1 else 0)‖ ≤
        Real.sqrt X * threePrice q + 1 :=
  (thirds_budget hχ hX).thirds_mangoldt hχ hX (by norm_num) (by norm_num)

/-- This statement is definitionally Edge.CharacterEstimate at δ = 1/200. -/
theorem thirds_character {N : ℕ} (hN : 128 ≤ N) :
    ∀ (r : ℕ) [NeZero r], ∀ ψ : DirichletCharacter ℂ r, ψ.IsPrimitive →
      ‖mangoldtSum ψ (thirds N (1/200)) -
        (if r = 1 then laplaceTransform (thirds N (1/200)) 1 else 0)‖ ≤
      Real.sqrt N * (2.978 * Real.log r + 5.063 + (if r = 1 then 1.023 else 0)) + 1 := by
  intro r _ ψ hψ
  exact thirds_uniform hψ (by exact_mod_cast hN : (128:ℝ) ≤ N)

/-- Coefficients in the order expected by Explicit.traces_bound_pointwise. -/
theorem thirds_affine (hχ : χ.IsPrimitive) (hX : 128 ≤ X) :
    ‖mangoldtSum χ (thirds X (1/200)) -
      (if q = 1 then laplaceTransform (thirds X (1/200)) 1 else 0)‖ ≤
      (Real.sqrt X * 2.978) * Real.log q + (Real.sqrt X * 5.063 + 1) +
        (if q = 1 then Real.sqrt X * 1.023 else 0) := by
  refine (thirds_uniform hχ hX).trans (le_of_eq ?_)
  unfold threePrice
  split_ifs <;> ring

end CentralRamp.RealPoles
end

end

section

/-! Sharpen the digamma estimate at every positive argument using the
    trapezoidal inequality for 1/x and the finite shift bound. -/

noncomputable section
namespace CentralRamp.RealPoles

open GoldbachR581 PrimePowerAP.FourPole CentralRamp.ZeroBridge
open Conjectures.Goldbach.GmUnsmoothPsiApAux (GRHHyp)

private lemma log_step {x : ℝ} (hx : 0 < x) :
    Real.log (x+1) - Real.log x ≤ 1/(2*x) + 1/(2*(x+1)) := by
  have h1 : 1 ≤ (x+1)/x := (le_div_iff₀ hx).mpr (by linarith)
  have h := Real.self_le_sinh_iff.mpr (Real.log_nonneg h1)
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (by positivity),
    Real.log_div (by positivity) hx.ne'] at h
  refine h.trans (le_of_eq ?_)
  rw [inv_div]
  field_simp
  ring

theorem digamma_le_log_sub {x : ℝ} (hx : 0 < x) :
    (Complex.digamma (x : ℂ)).re ≤ Real.log x - 1/(2*x) := by
  have hb (N : ℕ) : Real.log (x + (N : ℝ)) - ∑ j ∈ Finset.range N, 1/(x+(j : ℝ)) ≤
      Real.log x - 1/(2*x) + 1/(2*(x+(N : ℝ))) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.cast_succ, ← add_assoc, Finset.sum_range_succ]
      have hs := log_step (show 0 < x + (N : ℝ) by positivity)
      rw [show 1/(x+(N : ℝ)) = 2*(1/(2*(x+(N : ℝ)))) by field_simp]
      linarith only [ih, hs]
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
  have hd : 1/(2*(x+((n+1 : ℕ) : ℝ))) ≤ 1/((n : ℝ)+1) := by
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  linarith only [hd, hn, hb (n+1), digamma_re_le_shift hx (n+1)]

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- A primitive-character price with the full 1/(2x) improvement. -/
theorem sharp_pole (hχ : χ.IsPrimitive) {a : ℝ} {k : ℕ}
    (ha : 6 + (k : ℝ) ≤ 1/2+a) :
    FiniteBound χ (pole a)
      (Real.log (q : ℝ) / 2 + (Real.log ((a + 3/2) / (2 * Real.pi)) - 1/(a+3/2)) / 2 +
        1 / (32 * 2^k) + (if q = 1 then 1/(a-1/2) + 1/(a+1/2) else 0)) := by
  classical
  have grh : GRHHyp := LFunction_ne_zero_of_half_lt_re
  have ha' : 1/2 < a := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hp : 0 < a + 3/2 := by linarith
  have hlog : Real.log ((a + 3/2) / (2 * Real.pi)) =
      Real.log ((a+3/2)/2) - Real.log Real.pi := by
    rw [show (a + 3/2) / (2 * Real.pi) = (a+3/2)/2 / Real.pi by ring,
      Real.log_div (by positivity) Real.pi_pos.ne']
  have hgamma (x : ℝ) (hx : 0 < x) (hx' : x ≤ (a + 3/2)/2) :
      (Complex.digamma (x : ℂ)).re ≤ Real.log ((a + 3/2)/2) - 1/(a+3/2) := by
    exact (digamma_le_log_sub hx).trans (sub_le_sub (Real.log_le_log hx hx')
      (one_div_le_one_div_of_le (by positivity) (by linarith)))
  have hd := logDeriv_le χ ha
  intro Z hZ
  simp only [pole, sq_abs, hlog]
  by_cases hq : q = 1
  · subst q
    have hc : χ = 1 := DirichletCharacter.level_one _
    subst χ
    rw [DirichletCharacter.LFunction_modOne_eq] at hZ hd ⊢
    simp only [ite_true, Nat.cast_one, Real.log_one]
    have hg := hgamma ((1/2+a)/2) (by linarith) (by linarith)
    linarith only [hadamard_riemannZeta grh ha' Z hZ, hg, hd]
  · have hqp : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    have hqR : 0 < (q : ℝ) := by exact_mod_cast hqp
    have hb := hadamard_primitive_dirichlet grh (by omega : 2 ≤ q) χ hχ ha' Z hZ
    rw [Real.log_div hqR.ne' Real.pi_pos.ne'] at hb
    rw [if_neg hq]
    have hg := hgamma ((1/2 + a + if χ.Even then (0 : ℝ) else 1)/2)
      (by split <;> linarith) (by split <;> linarith)
    linarith only [hb, hg, hd]

lemma anchor_log {x u b : ℝ} (hx : 0 < x) (hu : 0 < u)
    (hb : Real.log u ≤ b) :
    Real.log (x/(2*Real.pi)) ≤ b + x / (6.283*u) - 1 := by
  have hpi : 6.283 ≤ 2 * Real.pi := by linarith [Real.pi_gt_d4]
  have h := Real.log_le_sub_one_of_pos (show 0 < x / (2*Real.pi) / u by positivity)
  rw [Real.log_div (by positivity) hu.ne', div_div] at h
  have hle := div_le_div_of_nonneg_left hx.le (show 0 < 6.283*u by positivity)
    (mul_le_mul_of_nonneg_right hpi hu.le)
  linarith

lemma anchor_seven : Real.log (((11 : ℝ)/2+3/2)/(2*Real.pi)) ≤ 0.109 := by
  have hr : Real.log (9/8) ≤ 0.117784 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (9:ℝ) = 3^2 by norm_num, show (8:ℝ) = 2^3 by norm_num,
      Real.log_pow, Real.log_pow]
    push_cast
    linarith [Real.log_three_lt_d9, Real.log_two_gt_d9]
  exact (anchor_log (x := 11/2+3/2) (by norm_num) (by norm_num) hr).trans (by norm_num)

lemma anchor_six : Real.log 6 ≤ 1.792 := by
  rw [show (6 : ℝ) = 2*3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]

def sharpPrice (q : ℕ) : ℝ :=
  2.978 * Real.log (q : ℝ) + 4.850 + (if q = 1 then 1.023 else 0)

theorem three_sharp_bound (hχ : χ.IsPrimitive) : FiniteBound χ three (sharpPrice q) := by
  have h₁ := (sharp_pole hχ (a := 11/2) (k := 0) (by norm_num)).scale
    (show (0 : ℝ) ≤ 2.530 by norm_num)
  have h₂ := (sharp_pole hχ (a := 75/2) (k := 12) (by norm_num)).scale
    (show (0 : ℝ) ≤ 1.423 by norm_num)
  have h₃ := (sharp_pole hχ (a := 425/2) (k := 12) (by norm_num)).scale
    (show (0 : ℝ) ≤ 2.003 by norm_num)
  have h32 : Real.log 32 ≤ 3.466 := by
    rw [show (32 : ℝ) = 2^5 by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have l₁ := anchor_seven
  have l₂ : Real.log (((75 : ℝ)/2 + 3/2)/(2*Real.pi)) ≤ 1.827 :=
    (anchor_log (x := 75/2+3/2) (by norm_num) (by norm_num) anchor_six).trans (by norm_num)
  have l₃ : Real.log (((425 : ℝ)/2 + 3/2)/(2*Real.pi)) ≤ 3.531 :=
    (anchor_log (x := 425/2+3/2) (by norm_num) (by norm_num) h32).trans (by norm_num)
  refine ((h₁.add h₂).add h₃).mono (fun _ _ => le_rfl) ?_
  unfold sharpPrice
  split_ifs <;> norm_num at l₁ l₂ l₃ ⊢ <;> linarith only [l₁, l₂, l₃]

variable {X : ℝ}

theorem thirds_sharp_budget (hχ : χ.IsPrimitive) (hX : 128 ≤ X) :
    ZeroBudget χ (thirds X (1/200)) (Real.sqrt X * sharpPrice q) 1 :=
  (three_sharp_bound hχ).thirds_budget hχ hX (by norm_num) (by norm_num)
    (Spectrum.norm_shape (by linarith : 0 < X))

theorem thirds_sharp (hχ : χ.IsPrimitive) (hX : 128 ≤ X) :
    ‖mangoldtSum χ (thirds X (1/200)) -
      (if q = 1 then laplaceTransform (thirds X (1/200)) 1 else 0)‖ ≤
        Real.sqrt X * sharpPrice q + 1 :=
  (thirds_sharp_budget hχ hX).thirds_mangoldt hχ hX (by norm_num) (by norm_num)

theorem thirds_sharp_character {N : ℕ} (hN : 128 ≤ N) :
    ∀ (r : ℕ) [NeZero r], ∀ ψ : DirichletCharacter ℂ r, ψ.IsPrimitive →
      ‖mangoldtSum ψ (thirds N (1/200)) -
        (if r = 1 then laplaceTransform (thirds N (1/200)) 1 else 0)‖ ≤
      Real.sqrt N * (2.978 * Real.log r + 4.850 + (if r = 1 then 1.023 else 0)) + 1 := by
  intro r _ ψ hψ
  exact thirds_sharp hψ (by exact_mod_cast hN : (128:ℝ) ≤ N)

lemma absorb_one (q : ℕ) (hX : 128 ≤ X) :
    Real.sqrt X * sharpPrice q + 1 ≤ Real.sqrt X * threePrice q := by
  have hs : (5 : ℝ) ≤ Real.sqrt X := Real.le_sqrt_of_sq_le (by linarith)
  unfold sharpPrice threePrice
  linarith only [hs]

/-- The cost 5.063 already covers the sum of absolute values of the trivial
    and nontrivial zeros, even at X = 128. -/
theorem thirds_abs_all (hχ : χ.IsPrimitive) (hX : 128 ≤ X) :
    (∑' z, ‖dirichletCriticalZeroTerm χ (laplaceTransform (thirds X (1/200))) z‖) +
    (∑' n, ‖laplaceTransform (thirds X (1/200)) (dirichletTrivialZero χ n)‖) ≤
      Real.sqrt X * threePrice q :=
  (thirds_sharp_budget hχ hX).abs_sum.trans (absorb_one q hX)

theorem thirds_all (hχ : χ.IsPrimitive) (hX : 128 ≤ X) :
    ‖mangoldtSum χ (thirds X (1/200)) -
      (if q = 1 then laplaceTransform (thirds X (1/200)) 1 else 0)‖ ≤
        Real.sqrt X * threePrice q :=
  (thirds_sharp hχ hX).trans (absorb_one q hX)

end CentralRamp.RealPoles
end

end

section

-- SPDX-License-Identifier: Apache-2.0
/-! The low real pole is charged once per conductor. First sum the primitive
characters, then take norms. In particular the bound also holds at q = 1. -/
open Finset ArithmeticFunction Conjectures.Goldbach.GmUnsmoothPsiApAux
open CentralRamp.Explicit.MassCheck CentralRamp.Explicit.PriceGrid

namespace CentralRamp.Hybrid

private def headPrice (n : ℕ) : ℕ :=
  if n < 2 then 0 else (n-1)*logHi n / n^4 + 1

private theorem head_sum : ∑ n ∈ range 16, headPrice n ≤ 123000 := by
  have h : blockSum headPrice 0 16 ≤ 123000 := by decide +kernel
  rwa [blockSum_eq,zero_add,Nat.Ico_zero_eq_range] at h

noncomputable section
variable {q : ℕ}

private def term4 (χ : chars q) (n : ℕ) : ℂ :=
  LSeries.term (fun k => χ (k : ZMod q) * (vonMangoldt k : ℂ)) (4:ℂ) n

private theorem term4_bound [NeZero q] {n : ℕ} (hn : 2 ≤ n) :
    ‖∑ χ ∈ prim q, term4 χ n‖ ≤ ((n:ℝ)-1)*Real.log n / (n:ℝ)^4 := by
  simp only [term4,LSeries.term,ite_eq_right (by omega : n ≠ 0),Complex.cpow_ofNat]
  rw [← sum_div, ← sum_mul, norm_div, norm_mul, norm_pow, Complex.norm_natCast,
    Complex.norm_real,Real.norm_of_nonneg vonMangoldt_nonneg]
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  exact div_le_div_of_nonneg_right
    (mul_le_mul (norm_primitive_trace_le (q := q) hn) vonMangoldt_le_log vonMangoldt_nonneg
      (by linarith only [hn'])) (by positivity)

private theorem term4_head [NeZero q] (n : ℕ) :
    1000000 * ‖∑ χ ∈ prim q, term4 χ n‖ ≤ (headPrice n:ℝ) := by
  by_cases hn : n < 2
  · interval_cases n <;> simp [headPrice,term4,LSeries.term,vonMangoldt_apply_one]
  have hn1 : 1 ≤ n := by omega
  have hl := (log_bounds hn1).2
  unfold L at hl
  have hu := div_upper ((n-1)*logHi n) (n^4) (by positivity)
  rw [headPrice,ite_eq_right hn]
  refine le_trans ?_ hu
  rw [Nat.cast_mul,Nat.cast_sub hn1,Nat.cast_one,Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_left (term4_bound (q := q) (le_of_not_gt hn))
    (by norm_num : (0:ℝ) ≤ 1000000)).trans ?_
  rw [← mul_div_assoc, mul_left_comm]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr (by exact_mod_cast hn1))) (by positivity)

private theorem term4_tail [NeZero q] {n : ℕ} (hn : 16 ≤ n) :
    ‖∑ χ ∈ prim q, term4 χ n‖ ≤ (1/5)/((n:ℝ)-1) - (1/5)/(n:ℝ) := by
  have hn' : (16:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hp' : 0 < (n:ℝ)-1 := by linarith
  have hl : Real.log n ≤ (n:ℝ)/5 := by
    have hu := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)/16 by positivity)
    rw [Real.log_div hp.ne' (by norm_num),show (16:ℝ) = 2^4 by norm_num,Real.log_pow] at hu
    push_cast at hu
    linarith only [hu,Real.log_two_lt_d9,hn']
  refine (term4_bound (q := q) (by omega : 2 ≤ n)).trans ?_
  calc
    _ ≤ (n:ℝ)*(n/5)/(n:ℝ)^4 :=
      div_le_div_of_nonneg_right (mul_le_mul (by linarith) hl (Real.log_natCast_nonneg _) hp.le)
        (by positivity)
    _ = (1/5)/((n:ℝ)*n) := by field_simp
    _ ≤ (1/5)/(((n:ℝ)-1)*n) := div_le_div_of_nonneg_left (by norm_num)
      (mul_pos hp' hp) (mul_le_mul_of_nonneg_right (sub_le_self _ (by norm_num)) hp.le)
    _ = _ := by field_simp; ring

private theorem series4_bound (q : ℕ) [NeZero q] :
    ‖∑' n, ∑ χ ∈ prim q, term4 χ n‖ ≤ 0.14 := by
  let g := fun n => ‖∑ χ ∈ prim q, term4 χ n‖
  have h0 : ∀ n, 0 ≤ g n := fun _ => norm_nonneg _
  have hr (N : ℕ) : ∑ n ∈ range (N+16), g n ≤ 0.14 - (1/5)/((N:ℝ)+15) := by
    induction N with
    | zero =>
      have hl : 1000000 * (∑ n ∈ range 16, g n) ≤ 123000 := by
        rw [mul_sum]
        refine le_trans (b := ∑ n ∈ range 16, (headPrice n:ℝ)) (sum_le_sum fun n _ =>
          term4_head (q := q) n) ?_
        exact_mod_cast head_sum
      norm_num
      linarith only [hl]
    | succ N ih =>
      have ht : g (N+16) ≤ (1/5)/((N:ℝ)+15) - (1/5)/((N:ℝ)+16) := by
        have h := term4_tail (q := q) (by omega : 16 ≤ N+16)
        push_cast at h
        rwa [show (N:ℝ)+16-1 = (N:ℝ)+15 by ring] at h
      rw [Nat.succ_add,sum_range_succ,Nat.cast_succ,show (N:ℝ)+1+15 = (N:ℝ)+16 by ring]
      linarith only [ih,ht]
  have hall (s : Finset ℕ) : ∑ n ∈ s, g n ≤ 0.14 := by
    let N := s.sup id
    have hsub : s ⊆ range (N+16) := by
      intro n hn
      have hn' : n ≤ N := le_sup (f := id) hn
      exact mem_range.mpr (by omega)
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => h0 n)).trans
      ((hr N).trans (sub_le_self _ (by positivity)))
  have hs : Summable g := summable_of_sum_le h0 hall
  exact (norm_tsum_le_tsum_norm hs).trans (Real.tsum_le_of_sum_le h0 hall)

/-- The exact input of CompactMoment.last_price_of_trace. -/
theorem sum_logDeriv_four (q : ℕ) [NeZero q] :
    (∑ χ ∈ prim q, (logDeriv χ.LFunction (4 : ℂ)).re) ≤ 0.14 := by
  have hz : 1 < (4:ℂ).re := by norm_num
  have he (χ : chars q) : (∑' n, term4 χ n) = -logDeriv χ.LFunction (4:ℂ) := by
    rw [logDeriv_apply, χ.deriv_LFunction_eq_deriv_LSeries hz, χ.LFunction_eq_LSeries hz, ← neg_div]
    exact χ.LSeries_twist_vonMangoldt_eq hz
  have hs (χ : chars q) (_ : χ ∈ prim q) : Summable (term4 χ) :=
    χ.LSeriesSummable_twist_vonMangoldt hz
  have h := series4_bound q
  rw [Summable.tsum_finsetSum hs] at h
  simp_rw [he, sum_neg_distrib, norm_neg] at h
  rw [← Complex.re_sum]
  exact (Complex.re_le_norm _).trans h

end
end CentralRamp.Hybrid

end

section

/-! The COMPACT.md coefficients, priced by odd conductor. -/
noncomputable section
namespace CentralRamp.CompactMoment
open CentralRamp.Hybrid CentralRamp.RealPoles
open GoldbachR581 PrimePowerAP.FourPole ArithmeticFunction
open Conjectures.Goldbach.GmUnsmoothPsiApAux (GRHHyp)
open scoped Classical

variable {q : ℕ} [NeZero q] {a e o b c : ℝ}

private def G (x : ℝ) := ((Complex.digamma ((x/2 : ℝ) : ℂ)).re - Real.log Real.pi) / 2

private lemma arch {x u v : ℝ} (hx : 0 < x) (hu : 0 < u) (hv : Real.log u ≤ v) :
    G x ≤ (v + x / (6.283*u) - 1 - 1/x)/2 := by
  have hg := digamma_le_log_sub (by positivity : 0 < x/2)
  rw [show 2*(x/2) = x by ring] at hg
  have hl := anchor_log hx hu hv
  rw [show x/(2*Real.pi) = x/2/Real.pi by ring, Real.log_div (by positivity) Real.pi_pos.ne'] at hl
  unfold G
  linarith

private def principal (a : ℝ) := 1/(a-1/2) + 1/(a+1/2)

private lemma arch_hadamard (ha : 1/2 < a) (he : G (1/2+a) ≤ e) (ho : G (1/2+a+1) ≤ o)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    FiniteBound χ (pole a)
      (Real.log q / 2 + (if χ.Even then e else o) +
        (if q = 1 then principal a else 0) +
        (logDeriv χ.LFunction ((1/2+a : ℝ):ℂ)).re) := by
  have grh : GRHHyp := LFunction_ne_zero_of_half_lt_re
  unfold G at he ho
  intro Z hZ
  simp only [pole, sq_abs]
  by_cases hq : q = 1
  · subst q
    have hc : χ = 1 := DirichletCharacter.level_one _
    subst χ
    have hp : (1 : DirichletCharacter ℂ 1).Even := DirichletCharacter.even_one
    rw [DirichletCharacter.LFunction_modOne_eq] at hZ ⊢
    simp only [ite_true, hp, principal, Nat.cast_one, Real.log_one]
    linarith only [hadamard_riemannZeta grh ha Z hZ, he]
  · have hpN : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    have hp : 0 < (q : ℝ) := Nat.cast_pos.mpr hpN
    have hb := hadamard_primitive_dirichlet grh (by omega : 2 ≤ q) χ hχ ha Z hZ
    rw [Real.log_div hp.ne' Real.pi_pos.ne'] at hb
    rw [ite_eq_right hq]
    by_cases h : χ.Even
    · rw [ite_eq_left h, add_zero] at hb
      rw [ite_eq_left h]
      linarith only [hb,he]
    · rw [ite_eq_right h] at hb ⊢
      linarith only [hb,ho]

/-- At q = 1 the character is even. At all other conductors only the
    parity imbalance remains. The same constant pays for either case. -/
private lemma arch_block (hq : Odd q) (heo : e ≤ o) (hd : (o-e)/2 ≤ principal a) :
    (∑ χ ∈ prim q, ((if χ.Even then e else o) + (if q = 1 then principal a else 0))) ≤
      (prim q).card * ((e+o)/2) + principal a := by
  rw [Finset.sum_add_distrib, sum_primitive_parity hq, Finset.sum_const, nsmul_eq_mul]
  by_cases h : q = 1
  · subst q
    have ht : prim 1 = {1} := by
      ext χ
      rw [mem_prim, Finset.mem_singleton, DirichletCharacter.level_one χ]
      exact iff_of_true DirichletCharacter.conductor_one rfl
    simp only [ht, Finset.card_singleton, Nat.cast_one, moebius_apply_one, Int.cast_one,
      ite_true, one_mul]
    linarith
  · rw [ite_eq_right h, mul_zero, add_zero]
    have hm : |(moebius q : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := q)
    have hl := mul_le_mul_of_nonpos_right (abs_le.mp hm).1
      (show (e-o)/2 ≤ 0 by linarith)
    linarith only [hl,hd]

private theorem priced_pole (hq : Odd q) (ha : 1/2 < a) (he : G (1/2+a) ≤ e)
    (ho : G (1/2+a+1) ≤ o) (heo : e ≤ o) (hd : (o-e)/2 ≤ principal a)
    (hL : (∑ χ ∈ prim q, (logDeriv χ.LFunction ((1/2+a : ℝ) : ℂ)).re) ≤
      (prim q).card*b + c) :
    Block q (pole a) ((prim q).card * (Real.log q/2 + (e+o)/2 + b) + principal a + c) := by
  have hpos (t : ℝ) : 0 ≤ pole a t := by
    have : 0 < a := by linarith
    unfold pole
    positivity
  have hb (χ : DirichletCharacter ℂ q) (hχ : χ ∈ prim q) :=
    of_finite χ (arch_hadamard ha he ho (mem_prim.mp hχ)) hpos
  refine ⟨fun χ hχ => (hb χ hχ).1, (Finset.sum_le_sum fun χ hχ => (hb χ hχ).2).trans ?_⟩
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hh := arch_block hq heo hd
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hh
  linarith only [hh, hL]

private theorem tall_pole (hq : Odd q) (ha : 18 ≤ 1/2+a)
    (he : G (1/2+a) ≤ e) (ho : G (1/2+a+1) ≤ o) (heo : e ≤ o)
    (hd : (o-e)/2 ≤ principal a) :
    Block q (pole a)
      ((prim q).card * (Real.log q/2 + (e+o)/2 + 1/131072) + principal a + 0) := by
  refine priced_pole hq (by linarith) he ho heo hd ?_
  refine (Finset.sum_le_sum fun χ (_ : χ ∈ prim q) =>
    logDeriv_le χ (k := 12) (σ := 1/2+a) (by norm_num <;> linarith)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, add_zero]
  norm_num

private lemma log25 : Real.log 25 ≤ 3.218876 := by
  rw [show (25:ℝ) = 5^2 by norm_num, Real.log_pow]
  push_cast
  linarith [Real.log_five_lt_d9]

private lemma log50 : Real.log 50 ≤ 3.912024 := by
  rw [show (50:ℝ) = 2*25 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_lt_d9, log25]

private lemma logHalf25 : Real.log (25/2) ≤ 2.525729 := by
  rw [Real.log_div (by norm_num) (by norm_num)]
  linarith [Real.log_two_gt_d9, log25]

private lemma logEight25 : Real.log (25/8) ≤ 1.139435 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2^3 by norm_num, Real.log_pow]
  push_cast
  linarith [Real.log_two_gt_d9, log25]

private lemma logFourFifths : Real.log (4/5) ≤ -0.223143 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9, Real.log_five_gt_d9]

private lemma logSixteen : Real.log ((4/5)^2) ≤ -0.446286 := by
  rw [Real.log_pow]
  push_cast
  linarith [logFourFifths]

def price (q : ℕ) (α β c : ℝ) :=
  ((prim q).card:ℝ) * (α*Real.log q + β) + c

private theorem relax {f : ℝ → ℝ} {b' c' : ℝ} (h : Block q f (price q a b c))
    (hb : b ≤ b') (hc : c ≤ c') : Block q f (price q a b' c') := by
  refine h.convert (fun _ => rfl) ?_
  unfold price
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) (Nat.cast_nonneg _)) hc

/-- Price a single difference of two successively doubled windows.
    The first three moments see no integers and the last sees only 2. -/
theorem diff_price {d : ℝ} (hq : Odd q) (hd : 0 < d) (hu : d ≤ 2/125)
    {P : ℝ} (hp : Block q (pole (1.25/d)) P) :
    Block q (diffShape d) (0.5985 * P + d * (
      0.0861 * ((prim q).card * trivialPrice (0.97*d) (0.25*d) + 1/4) +
      0.1233 * ((prim q).card * trivialPrice (1.44*d) (0.36*d) + 1/4) +
      0.022 * ((prim q).card * trivialPrice (2.2*d) (0.48*d) + 1/4) +
      0.13688 * ((prim q).card * trivialPrice 0.693147 (0.42*d) + 1/4 +
        0.693148 * (0.708 * (3/(8*(0.42*d))))))) := by
  have h₁ := (before_two (y := 0.97*d) (s := 0.25*d) hq (by positivity)
    (by linarith) (by linarith)).scale (show (0:ℝ) ≤ 0.0861 by norm_num)
  have h₂ := (before_two (y := 1.44*d) (s := 0.36*d) hq (by positivity)
    (by linarith) (by linarith)).scale (show (0:ℝ) ≤ 0.1233 by norm_num)
  have h₃ := (before_two (y := 2.2*d) (s := 0.48*d) hq (by positivity)
    (by linarith) (by linarith)).scale (show (0:ℝ) ≤ 0.022 by norm_num)
  have h₄ := (at_two (s := 0.42*d) hq (by positivity)
    (by linarith)).scale (show (0:ℝ) ≤ 0.13688 by norm_num)
  have h := ((hp.scale (show (0:ℝ) ≤ 0.5985 by norm_num)).add
    ((((h₁.add h₂).add h₃).add h₄).scale hd.le))
  refine h.convert (fun t => ?_) le_rfl
  unfold diffShape
  ring

set_option maxHeartbeats 1200000 in
theorem diff_price_0_sharp (hq : Odd q) :
    Block q (diffShape (1/250)) (price q 0.29925 1.27557 0.06418) := by
  have hp := tall_pole hq (a := 1.25/(1/250)) (e := 1.9526) (o := 1.9542) (by norm_num)
    ((arch (x := 1/2+1.25/(1/250)) (u := 50) (by norm_num) (by norm_num) log50).trans (by norm_num))
    ((arch (x := 1/2+1.25/(1/250)+1) (u := 50) (by norm_num) (by norm_num) log50).trans (by norm_num))
    (by norm_num) (by norm_num [principal])
  refine (diff_price hq (d := 1/250) (by norm_num) (by norm_num) hp).convert (fun _ => rfl) ?_
  unfold price trivialPrice principal
  norm_num
  linarith only [Nat.cast_nonneg (α := ℝ) (prim q).card]

theorem diff_price_0 (hq : Odd q) :
    Block q (diffShape (1/250)) (price q 0.29925 1.27663 0.06458) :=
  relax (diff_price_0_sharp hq) (by norm_num) (by norm_num)

set_option maxHeartbeats 1200000 in
theorem diff_price_1_sharp (hq : Odd q) :
    Block q (diffShape (1/125)) (price q 0.29925 1.06854 0.06838) := by
  have hp := tall_pole hq (a := 1.25/(1/125)) (e := 1.60523) (o := 1.60843) (by norm_num)
    ((arch (x := 1/2+1.25/(1/125)) (u := 25) (by norm_num) (by norm_num) log25).trans (by norm_num))
    ((arch (x := 1/2+1.25/(1/125)+1) (u := 25) (by norm_num) (by norm_num) log25).trans (by norm_num))
    (by norm_num) (by norm_num [principal])
  refine (diff_price hq (d := 1/125) (by norm_num) (by norm_num) hp).convert (fun _ => rfl) ?_
  unfold price trivialPrice principal
  norm_num
  linarith only [Nat.cast_nonneg (α := ℝ) (prim q).card]

theorem diff_price_1 (hq : Odd q) :
    Block q (diffShape (1/125)) (price q 0.29925 1.07016 0.06926) :=
  relax (diff_price_1_sharp hq) (by norm_num) (by norm_num)

set_option maxHeartbeats 1200000 in
theorem diff_price_2_sharp (hq : Odd q) :
    Block q (diffShape (2/125)) (price q 0.29925 0.86194 0.07678) := by
  have hp := tall_pole hq (a := 1.25/(2/125)) (e := 1.25708) (o := 1.26352) (by norm_num)
    ((arch (x := 1/2+1.25/(2/125)) (u := 25/2) (by norm_num) (by norm_num) logHalf25).trans (by norm_num))
    ((arch (x := 1/2+1.25/(2/125)+1) (u := 25/2) (by norm_num) (by norm_num) logHalf25).trans (by norm_num))
    (by norm_num) (by norm_num [principal])
  refine (diff_price hq (d := 2/125) (by norm_num) (by norm_num) hp).convert (fun _ => rfl) ?_
  unfold price trivialPrice principal
  norm_num
  linarith only [Nat.cast_nonneg (α := ℝ) (prim q).card]

theorem diff_price_2 (hq : Odd q) :
    Block q (diffShape (2/125)) (price q 0.29925 0.86427 0.07861) :=
  relax (diff_price_2_sharp hq) (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
theorem last_price_of_trace_sharp (hq : Odd q)
    (hL : (∑ χ ∈ prim q, (logDeriv χ.LFunction (4 : ℂ)).re) ≤ 0.14) :
    Block q lastShape (price q 1.59650 0.43613 1.83385) := by
  have h₁ := priced_pole hq (a := 3.5) (e := -0.35075) (o := -0.21418)
    (b := 0) (c := 0.14) (by norm_num)
    ((arch (x := 1/2+3.5) (u := (4/5)^2) (by norm_num) (by norm_num) logSixteen).trans (by norm_num))
    ((arch (x := 1/2+3.5+1) (u := 4/5) (by norm_num) (by norm_num) logFourFifths).trans (by norm_num))
    (by norm_num) (by norm_num [principal])
    (by rw [show ((1/2+3.5 : ℝ) : ℂ) = 4 by norm_num, mul_zero, zero_add]; exact hL)
  have h₂ := tall_pole hq (a := 18.125) (e := 0.51653) (o := 0.54402) (by norm_num)
    ((arch (x := 1/2+18.125) (u := 3) (by norm_num) (by norm_num) Real.log_three_lt_d9.le).trans (by norm_num))
    ((arch (x := 1/2+18.125+1) (u := 25/8) (by norm_num) (by norm_num) logEight25).trans (by norm_num))
    (by norm_num) (by norm_num [principal])
  have hp := (h₁.scale (show (0:ℝ) ≤ 1.7995 by norm_num)).add
    (h₂.scale (show (0:ℝ) ≤ 1.3935 by norm_num))
  have t₁ := (before_two (y := 0.036) (s := 0.0088) hq (by norm_num)
    (by norm_num) (by norm_num)).scale (show (0:ℝ) ≤ 0.003881 by norm_num)
  have t₂ := (before_two (y := 0.056) (s := 0.0128) hq (by norm_num)
    (by norm_num) (by norm_num)).scale (show (0:ℝ) ≤ 0.004141 by norm_num)
  have t₃ := (before_two (y := 0.088) (s := 0.0224) hq (by norm_num)
    (by norm_num) (by norm_num)).scale (show (0:ℝ) ≤ 0.006315 by norm_num)
  have t₄ := (at_two (s := 0.0136) hq (by norm_num)
    (by norm_num)).scale (show (0:ℝ) ≤ 0.004654 by norm_num)
  have t₅ := (at_two (s := 0.0304) hq (by norm_num)
    (by norm_num)).scale (show (0:ℝ) ≤ 0.020331 by norm_num)
  have t₆ := (at_two (s := 0.105) hq (by norm_num)
    (by norm_num)).scale (show (0:ℝ) ≤ 0.055603 by norm_num)
  have t₇ := (at_four (s := 0.0192) hq (by norm_num)
    (by norm_num)).scale (show (0:ℝ) ≤ 0.001330 by norm_num)
  have t₈ := (at_four (s := 0.070) hq (by norm_num)
    (by norm_num)).scale (show (0:ℝ) ≤ 0.007517 by norm_num)
  have h := hp.add (((((((t₁.add t₂).add t₃).add t₄).add t₅).add t₆).add t₇).add t₈)
  refine h.convert (fun t => ?_) ?_
  · unfold lastShape
    ring
  unfold price trivialPrice principal
  norm_num
  linarith only [Nat.cast_nonneg (α := ℝ) (prim q).card]

theorem last_price_of_trace (hq : Odd q)
    (hL : (∑ χ ∈ prim q, (logDeriv χ.LFunction (4 : ℂ)).re) ≤ 0.14) :
    Block q lastShape (price q 1.59650 0.44257 1.95944) :=
  relax (last_price_of_trace_sharp hq hL) (by norm_num) (by norm_num)

theorem last_price_sharp (hq : Odd q) :
    Block q lastShape (price q 1.59650 0.43613 1.83385) :=
  last_price_of_trace_sharp hq (sum_logDeriv_four q)

/-- The final archimedean and arithmetic cost is unconditional in the
    frozen environment, including the log derivative at 4. -/
theorem last_price (hq : Odd q) :
    Block q lastShape (price q 1.59650 0.44257 1.95944) :=
  last_price_of_trace hq (sum_logDeriv_four q)

variable {X d : ℝ}

/-- Sum over all nontrivial zeros with Gm multiplicities. -/
def critical (χ : DirichletCharacter ℂ q) (X d : ℝ) :=
  ∑' z, dirichletCriticalZeroTerm χ (laplaceTransform (CentralRamp.ZeroBridge.thirds X d)) z

open CentralRamp.ZeroBridge

theorem critical_summable (χ : DirichletCharacter ℂ q) (hX : 0 < X) (hd : 0 < d) :
    Summable (fun z => dirichletCriticalZeroTerm χ (laplaceTransform (thirds X d)) z) :=
  (summable_norm_laplace_dirichletCriticalZero_of_cubic χ
    (tri_decay (Real.log_le_log (by positivity : 0 < X/3)
      (by linarith : X/3 ≤ 2*X/3)) hd)).of_norm

theorem Block.critical_sub {P : ℝ} (h : Block q (diffShape d) P)
    (hX : 0 < X) (hd : 0 < d)
    (hW : ∀ z : ℂ, z.re = 1/2 →
      ‖laplaceTransform (thirds X d) z - laplaceTransform (thirds X (2*d)) z‖ ≤
        Real.sqrt X * diffShape d |z.im|) :
    (∑ χ ∈ prim q, ‖critical χ X d - critical χ X (2*d)‖) ≤ Real.sqrt X * P := by
  let W := fun z => laplaceTransform (thirds X d) z - laplaceTransform (thirds X (2*d)) z
  refine le_trans ?_ (h.norm_le (W := W) (Real.sqrt_nonneg _) hW)
  refine Finset.sum_le_sum fun χ _ => le_of_eq (congrArg norm ?_)
  unfold critical
  rw [← (critical_summable χ hX hd).tsum_sub (critical_summable χ (d := 2*d) hX (by positivity))]
  refine tsum_congr fun z => ?_
  unfold dirichletCriticalZeroTerm W
  split <;> ring

theorem Block.critical_last {P : ℝ} (h : Block q lastShape P)
    (hW : ∀ z : ℂ, z.re = 1/2 →
      ‖laplaceTransform (thirds X (4/125)) z‖ ≤ Real.sqrt X * lastShape |z.im|) :
    (∑ χ ∈ prim q, ‖critical χ X (4/125)‖) ≤ Real.sqrt X * P :=
  h.norm_le (Real.sqrt_nonneg _) hW

end CentralRamp.CompactMoment
end

end
