import Conjectures.Bsd.ClosureExportRadcomC07C08
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_HeckeWeil_E1_Zeros
import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_HeckeWeil_E1_LogBound
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Conjectures.Bsd.LfunctionRational.Part62
import Conjectures.Bsd.ClosureSeedEc01b
import Conjectures.Bsd.ClosureBridgeLowerMega.FrozenTargets
import Conjectures.Bsd.LfunctionRational.Part106
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

section
/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
OAI/NumberTheory/BSD/RADCOM/C09/Energy/Ramps.lean. -/

/-!
# Analytic interface to the packet energy proof

Ramps here are centered, reflected at zero. The even ramps have no
shift at zero; their second derivatives are symmetric pairs of point
masses away from zero.
-/

section

noncomputable section

namespace Conjectures.Bsd.SpineP677

open Conjectures.Bsd.SeedC07 (logPrime)

/-- Ramp sum on first and second prime powers over the prime set `S`.

The sums are locally finite.
-/
def ramps (S : Set Nat.Primes) (b : Nat.Primes → ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' p : S, ∑ j ∈ Finset.Icc 1 2,
    let y := (j : ℕ) * logPrime p
    logPrime p * Real.exp (-y/2) * b p j * max (|x| - y) 0

/-- Difference bound up to bounded oscillations. -/
def Coarse (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, |f x - f y| ≤ C * (1 + |x-y|)

/-- Normalized power traces in the cases `j=1` and `j=2` we use. -/
def pairTrace (tr : Nat.Primes → ℤ) (p : Nat.Primes) (j : ℕ) : ℝ :=
  let t : ℝ := tr p / Real.sqrt p.val
  if j = 1 then t else t^2 - 2

/-- Leading ramps up to bounded oscillations + Lipschitz errors.
Analytic input on zeta and on the elliptic L-function respectively. -/
structure RampLaw (tr : Nat.Primes → ℤ) (a : ℕ) : Prop where
  scalar (S : Set Nat.Primes) (h : Sᶜ.Finite) :
    Coarse (fun x => ramps S (fun _ _ => 1) x -
      4 * (Real.exp (x/2) + Real.exp (-x/2)))
  elliptic (S : Set Nat.Primes) (h : Sᶜ.Finite) :
    Coarse (fun x => ramps S (pairTrace tr) x + a * x^2 / 2)

end Conjectures.Bsd.SpineP677
end
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
OAI/NumberTheory/BSD/RADCOM/C09/Energy/Laplace.lean (v4.36 port). -/

/-!
# Laplace values for integrated explicit formula

Take at `s=2,4,...`. The value is scaled by `s²`. We also prove
moment uniqueness, to invert a continuous function from these values.
-/

section

noncomputable section

open Real MeasureTheory Filter Set
open scoped Topology

namespace Conjectures.Bsd.SpineP677

/-- Laplace integral, normalized for integration twice. -/
structure Lap (s : ℝ) (f : ℝ → ℝ) (v : ℝ) : Prop where
  continuous : Continuous f
  int : IntegrableOn (fun x => f x * exp (-s*x)) (Ioi 0)
  eq : (∫ x in Ioi (0 : ℝ), f x * exp (-s*x)) = v / s^2

namespace Lap

variable {s v w : ℝ} {f g : ℝ → ℝ}

lemma of_pos (hs : 0 < s) (hv : 0 < v)
    (hc : Continuous f)
    (h : (∫ x in Ioi (0 : ℝ), f x * exp (-s*x)) = v / s^2) : Lap s f v := by
  refine ⟨hc, ?_, h⟩
  by_contra hn
  rw [integral_undef hn] at h
  exact (by positivity : 0 < v / s^2).ne h

lemma add (hf : Lap s f v) (hg : Lap s g w) :
    Lap s (fun x => f x + g x) (v+w) := by
  refine ⟨hf.continuous.add hg.continuous, ?_, ?_⟩
  · simp_rw [add_mul]
    exact hf.int.add hg.int
  · simp_rw [add_mul]
    rw [integral_add hf.int hg.int, hf.eq, hg.eq, add_div]


lemma sub (hf : Lap s f v) (hg : Lap s g w) :
    Lap s (fun x => f x - g x) (v-w) := by
  refine ⟨hf.continuous.sub hg.continuous, ?_, ?_⟩
  · simp_rw [sub_mul]
    exact hf.int.sub hg.int
  · simp_rw [sub_mul]
    rw [integral_sub hf.int hg.int, hf.eq, hg.eq, sub_div]

lemma const_mul (hf : Lap s f v) (c : ℝ) : Lap s (fun x => c * f x) (c*v) := by
  refine ⟨continuous_const.mul hf.continuous, ?_, ?_⟩
  · simp_rw [mul_assoc]
    exact hf.int.const_mul _
  · simp_rw [mul_assoc]
    rw [integral_const_mul, hf.eq, mul_div_assoc]

lemma div (hf : Lap s f v) (c : ℝ) : Lap s (fun x => f x / c) (v / c) := by
  simpa only [div_eq_inv_mul] using hf.const_mul c⁻¹

lemma congr (hf : Lap s f v) (hc : Continuous g) (he : EqOn f g (Ioi 0)) (hw : v = w) :
    Lap s g w := by
  have h : (fun x => f x * exp (-s*x)) =ᵐ[volume.restrict (Ioi 0)] (fun x => g x * exp (-s*x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [he hx]
  exact ⟨hc, hf.int.congr h, by rw [← integral_congr_ae h, hf.eq, hw]⟩


lemma tsum {ι : Type*} [Countable ι] (hs : 1 < s) {f : ι → ℝ → ℝ} {b v : ι → ℝ}
    (h : ∀ i, Lap s (f i) (v i))
    (hb : Summable b) (hf : ∀ i x, |f i x| ≤ b i * exp |x|)
    (hw : HasSum v w) :
    Lap s (fun x => ∑' i, f i x) w := by
  have hc : Continuous (fun x => ∑' i, f i x) := by
    have : Continuous (fun x => ∑' i, f i x / exp |x|) := by
      refine continuous_tsum (fun i => (h i).continuous.div (by fun_prop)
        (fun x => by positivity)) hb fun i x => ?_
      rw [norm_div, Real.norm_of_nonneg (exp_pos _).le, div_le_iff₀ (exp_pos _)]
      exact hf i x
    simp_rw [tsum_div_const] at this
    exact (this.mul (by fun_prop : Continuous (fun x => exp |x|))).congr fun _ =>
      div_mul_cancel₀ _ (exp_ne_zero _)
  let a (i : ι) (x : ℝ) := f i x * exp (-s*x)
  let B (i : ι) (x : ℝ) := b i * exp ((1-s)*x)
  have hsB (x : ℝ) : Summable (fun i => B i x) := hb.mul_right _
  have hiB : IntegrableOn (fun x => ∑' i, B i x) (Ioi 0) := by
    simp_rw [B, tsum_mul_right]
    exact (integrableOn_exp_mul_Ioi (by linarith : 1-s < 0) _).const_mul _

  have haB (i : ι) {x : ℝ} (hx : x ∈ Ioi 0) : ‖a i x‖ ≤ B i x := by
    unfold a B
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (exp_pos _).le]
    refine (mul_le_mul_of_nonneg_right (hf i x) (exp_pos _).le).trans ?_
    rw [mul_assoc, ← exp_add, abs_of_pos hx, show x + -s*x = (1-s)*x by ring]
  have hm (x : ℝ) : Summable (fun i => f i x) :=
    (hb.mul_right (exp |x|)).of_norm_bounded (fun i => hf i x)
  refine ⟨hc, hiB.mono' (hc.mul (by fun_prop)).aestronglyMeasurable ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [← tsum_mul_right]
    exact (norm_tsum_le_tsum_norm ((hm x).mul_right _).norm).trans
      (Summable.tsum_le_tsum (fun i => haB i hx) ((hm x).mul_right _).norm (hsB x))
  · refine HasSum.unique (L := .unconditional _) (f := fun i => ∫ x in Ioi (0 : ℝ), a i x) ?_ ?_
    · refine hasSum_integral_of_dominated_convergence B (fun i => (h i).int.1)
        (fun i => ?_) (ae_of_all _ hsB) hiB
        (ae_of_all _ fun x => (hm x).hasSum.mul_right _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using haB i hx
    · exact (hw.div_const _).congr_fun (fun i => (h i).eq)

lemma exponential (hs : 0 < s) {r : ℝ} (hr : r < s) :
    Lap s (fun x => exp (r*x)) (s^2/(s-r)) := by
  have hsr := sub_pos.mpr hr
  refine of_pos hs (by positivity) (by fun_prop) ?_
  simp_rw [← exp_add, ← add_mul, ← sub_eq_add_neg]
  rw [integral_exp_mul_Ioi (sub_neg.mpr hr), mul_zero, exp_zero, ← neg_sub s r]
  field_simp

lemma one (hs : 0 < s) : Lap s (fun _ => 1) s := by
  simpa [sq, hs.ne'] using exponential hs hs

lemma linear (hs : 0 < s) : Lap s (fun x => x) 1 := by
  refine of_pos hs one_pos continuous_id ?_
  have hg : Gamma 2 = 1 := by simp
  have := integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ)<2) hs
  norm_num [hg, neg_mul] at this ⊢
  simpa using this

lemma square (hs : 0 < s) : Lap s (fun x => x^2 / 2) (1/s) := by
  refine of_pos hs (by positivity) (by fun_prop) ?_
  have hg : Gamma 3 = 2 := by simp
  have := integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ)<3) hs
  norm_num [hg] at this
  simp_rw [div_mul_eq_mul_div, neg_mul]
  rw [integral_div, this]
  field_simp


lemma ramp (hs : 0 < s) {y : ℝ} (hy : 0 ≤ y) :
    Lap s (fun x => max (x-y) 0) (exp (-s*y)) := by
  refine of_pos hs (exp_pos _) (by fun_prop) ?_
  rw [← integral_indicator measurableSet_Ioi, ← integral_add_right_eq_self _ y]
  have h (x : ℝ) :
      (Ioi 0).indicator (fun u => max (u-y) 0 * exp (-s*u)) (x+y) =
      (Ioi 0).indicator (fun x => x * exp (-s*x) * exp (-s*y)) x := by
    rcases le_or_gt x 0 with hx|hx
    · simp [indicator, hx.not_gt, max_eq_right hx]
    · rw [indicator_of_mem (mem_Ioi.mpr (add_pos_of_pos_of_nonneg hx hy)),
        indicator_of_mem (mem_Ioi.mpr hx), add_sub_cancel_right, max_eq_left hx.le,
        mul_add, exp_add, mul_assoc]
  simp_rw [h]
  rw [integral_indicator measurableSet_Ioi, integral_mul_const, (linear hs).eq]
  ring

lemma cosine (hs : 0 < s) (t : ℝ) :
    Lap s (fun x => cos (t*x)) (s^2 * s / (s^2 + t^2)) := by
  refine of_pos hs (by positivity) (by fun_prop) ?_
  let z : ℂ := ⟨-s, t⟩
  have hz : z.re < 0 := neg_lt_zero.mpr hs
  have h := integral_re (integrableOn_exp_mul_complex_Ioi hz 0)
  rw [integral_exp_mul_complex_Ioi hz] at h
  calc
    _ = (-1 / z).re := by simpa [z, Complex.exp_re, mul_comm] using h
    _ = _ := by
      rw [Complex.div_re]
      simp [Complex.normSq_apply, z, ← sq]
      field_simp

/-- Uniqueness from Laplace values at positive even integers. -/
lemma zero_of_moments (h : ∀ n : ℕ, Lap (2 * ((n:ℝ) + 1)) f 0) {t : ℝ} (ht : 0 ≤ t) :
    f t = 0 := by
  let y (x : ℝ) := exp (-2*x)
  let F (x : ℝ) := f x * y x
  have cy : Continuous y := by unfold y; fun_prop
  have ym : ∀ᵐ x ∂(volume.restrict (Ioi 0)), y x ∈ Icc 0 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [mem_Ioi] at hx
    exact ⟨(exp_pos _).le, exp_le_one_iff.mpr (by linarith)⟩
  have iF : IntegrableOn F (Ioi 0) := by simpa [F,y] using (h 0).int
  have int {g : ℝ → ℝ} (hg : Continuous g) :
      IntegrableOn (fun x => g (y x) * F x) (Ioi 0) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hg.continuousOn
    exact iF.bdd_mul (hg.comp cy).aestronglyMeasurable
      (ym.mono fun x hx => hC _ hx)
  have poly (p : Polynomial ℝ) : (∫ x in Ioi (0:ℝ), p.eval (y x) * F x) = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      simp_rw [Polynomial.eval_add, add_mul]
      rw [integral_add (int p.continuous) (int q.continuous), ihp, ihq, add_zero]

    | monomial n a =>
      simp_rw [Polynomial.eval_monomial, y, F]
      have e (x : ℝ) :
          a * exp (-2*x)^n * (f x * y x) =
          a * (f x * exp (-(2 * ((n:ℝ)+1))*x)) := by
        rw [show -(2 * ((n:ℝ)+1))*x = -2*x + n*(-2*x) by ring, exp_add, exp_nat_mul]
        unfold y
        ring
      simp_rw [e]
      rw [integral_const_mul, (h n).eq, zero_div, mul_zero]
  have bound {g : ℝ → ℝ} (hg : Continuous g) :
      (∫ x in Ioi (0:ℝ), g (y x) * F x) ≤ 0 := by
    let b := ∫ x in Ioi (0:ℝ), ‖F x‖
    suffices h : ∀ ε : ℝ, 0 < ε → (∫ x in Ioi (0:ℝ), g (y x) * F x) ≤ ε * b by
      have hlim : Tendsto (fun ε : ℝ => ε * b) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_nhdsWithin_of_tendsto_nhds
          ((show Tendsto id (𝓝 (0:ℝ)) _ from tendsto_id).mul_const b))
      exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono h)
    intro ε he
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg.continuousOn ε he
    unfold b
    calc
      _ = ∫ x in Ioi (0:ℝ), g (y x) * F x - p.eval (y x) * F x := by
        rw [integral_sub (int hg) (int p.continuous), poly, sub_zero]
      _ ≤ ∫ x in Ioi (0:ℝ), ε * ‖F x‖ := by
        apply le_trans (le_abs_self _)
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (iF.norm.const_mul _) ?_
        filter_upwards [ym] with x hx
        rw [← sub_mul, norm_mul, Real.norm_eq_abs, abs_sub_comm]
        exact mul_le_mul_of_nonneg_right (hp _ hx).le (norm_nonneg _)
      _ = _ := integral_const_mul _ _
  by_contra ht0
  obtain ⟨δ, hd, ht'⟩ := exists_between (show 0 < y t from exp_pos _)
  let g (u : ℝ) := max (u-δ) 0 * F (log (max u δ) / -2)
  have cF : Continuous F := (h 0).continuous.mul cy
  have cg : Continuous g := by
    unfold g
    have : ∀ u : ℝ, max u δ ≠ 0 := fun u => (hd.trans_le (le_max_right ..)).ne'
    fun_prop (disch := exact this _)
  have eval (x : ℝ) : g (y x) * F x = max (y x - δ) 0 * F x ^ 2 := by
    unfold g
    rcases le_total (y x) δ with hx|hx
    · simp [max_eq_right (sub_nonpos.mpr hx)]
    · rw [max_eq_left hx]
      unfold y
      rw [log_exp, mul_div_cancel_left₀ _ (by norm_num : (-2:ℝ) ≠ 0)]
      ring

  refine (bound cg).not_gt ((integral_pos_iff_support_of_nonneg_ae ?_ (int cg)).mpr ?_)
  · filter_upwards with x
    simp only [Pi.zero_apply, eval]
    positivity
  · have ho : IsOpen (Function.support fun x => g (y x) * F x) :=
      ((cg.comp cy).mul cF).isOpen_support
    rw [Measure.restrict_apply ho.measurableSet]
    refine (ho.inter isOpen_Ioi).measure_pos _ ?_
    refine mem_closure_iff.mp (show t ∈ closure (Ioi 0) by rw [closure_Ioi]; exact ht) _ ho ?_
    rw [Function.mem_support, eval]
    have hm : 0 < max (y t - δ) 0 := (sub_pos.mpr ht').trans_le (le_max_left ..)
    have hF : F t ≠ 0 := mul_ne_zero ht0 (hd.trans ht').ne'
    positivity

end Lap

end Conjectures.Bsd.SpineP677
end
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
OAI/NumberTheory/HeckeWeil/E1/Hadamard.lean, through the disk approximation. -/

noncomputable section

open Set Filter Topology
open scoped Classical
namespace Conjectures.Bsd.SpineP677
open OAI.NumberTheory.HeckeWeil.E1

open Complex Metric

/-- Little-oh of quadratic exponential, global form. -/
def SmallGrowth (f : ℂ → ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z, ‖f z‖ ≤ Real.exp (C + ε * ‖z‖ ^ 2)

variable {f : ℂ → ℂ}

lemma SmallGrowth.disk (h : SmallGrowth f) {a} (ha : f a ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R in atTop, ∀ z ∈ sphere a (8 * R), ‖f z‖ ≤ ‖f a‖ * Real.exp (δ * R ^ 2) := by
  obtain ⟨C, hC⟩ := h (δ / 162) (by positivity)
  have ha' : 0 < ‖f a‖ := norm_pos_iff.mpr ha
  filter_upwards [eventually_ge_atTop ‖a‖, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (2 * (C - Real.log ‖f a‖) / δ)] with R hr h1 hc z hz
  rw [mem_sphere] at hz
  have hu : ‖z‖ ≤ 9 * R := by
    have := dist_triangle z a 0; rw [hz, dist_zero_right, dist_zero_right] at this; linarith
  apply (hC z).trans
  rw [← Real.exp_log ha', ← Real.exp_add, Real.exp_le_exp]
  have : ‖z‖ ^ 2 ≤ (9 * R) ^ 2 := by gcongr
  rw [div_le_iff₀ hδ] at hc
  nlinarith [show δ * R ≤ δ * R ^ 2 by gcongr; nlinarith]



/-- Formula for a difference of log derivatives by contributions from the roots,
with disk cutoff going to infinity. -/
lemma approx (hf : Entire f) (hs : SmallGrowth f) {a b : ℂ} (ha : f a ≠ 0) (hb : f b ≠ 0) :
    Tendsto (fun R : ℝ =>
      ∑ r ∈ hf.disk a (4 * R), ((a - r.val)⁻¹ - (b - r.val)⁻¹))
    atTop (𝓝 (logDeriv f a - logDeriv f b)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let δ := ε / (8 * (dist b a + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [hs.disk ha hδ, eventually_gt_atTop (dist b a)] with R hh hz
  have hR : 0 < R := dist_nonneg.trans_lt hz
  obtain ⟨g, hg, eq, hn⟩ := hf.factor_disk a (4 * R)
  let s := hf.disk a (4 * R)
  let P := fun z => ∏ r ∈ s, (z - r.val)
  change ∀ z, f z = P z * g z at eq
  have hp : 0 < ‖P a‖ := by
    rw [eq] at ha
    exact norm_pos_iff.mpr (left_ne_zero_of_mul ha)
  -- Pass relative growth bound to g: on radius 8R each removed factor is larger
  -- (or as large) in modulus as at a. Then use maximum principle.
  have hg' (w) (hw : w ∈ ball a (4 * R)) : ‖g w‖ ≤ ‖g a‖ * Real.exp (δ * R ^ 2) := by
    refine norm_le_of_forall_mem_frontier_norm_le (U := ball a (8 * R)) isBounded_ball
      hg.diff.diffContOnCl ?_ (subset_closure (ball_subset_ball (by linarith) hw))
    intro z hz
    rw [frontier_ball _ (by positivity)] at hz
    rw [← mul_le_mul_iff_right₀ hp]
    specialize hh z hz
    rw [eq, eq, norm_mul, norm_mul, mul_assoc] at hh
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hh
    simp only [P, norm_prod, ← dist_eq_norm]
    refine Finset.prod_le_prod₀ (fun _ _ => dist_nonneg) (fun r hr => ?_)
    rw [dist_comm a]
    linarith only [hf.mem_disk.mp hr, mem_sphere.mp hz, dist_triangle z r.val a]
  -- So the g contribution to the difference of log derivatives is negligible.
  have key := logDeriv_dist hR (by positivity) hg.diff.differentiableOn hn hg' hz
  have hd (z) (hz : f z ≠ 0) :
      logDeriv f z = (∑ r ∈ s, (z - r.val)⁻¹) + logDeriv g z := by
    rw [eq] at hz
    calc
      _ = logDeriv P z + logDeriv g z :=
        (congrArg (fun h => logDeriv h z) (funext eq)).trans
          (logDeriv_mul z (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz)
            (by fun_prop) (hg.diff z))
      _ = _ := by
        unfold P
        rw [logDeriv_fun_prod (f := fun (r : Root f) z => z - r.val)
          (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hz)) (by intros; fun_prop)]
        simp [logDeriv_apply]
  rw [hd a ha, hd b hb, Finset.sum_sub_distrib, dist_eq_norm]
  rw [dist_eq_norm] at key
  apply lt_of_le_of_lt (le_trans _ key)
  · unfold δ; field_simp; nlinarith
  · apply le_of_eq; congr 1; abel

end Conjectures.Bsd.SpineP677
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
OAI/NumberTheory/BSD/RADCOM/C09/Energy/Spectrum.lean. -/

noncomputable section

open Real MeasureTheory Filter Set
open scoped Topology

namespace Conjectures.Bsd.SpineP677

open OAI.NumberTheory.HeckeWeil.E1

/-- Laplace interpolation points. -/
def Grid (s : ℝ) : Prop := ∃ n : ℕ, s = 2 * (n+1)

lemma Grid.gt_one {s : ℝ} (h : Grid s) : 1 < s := by
  obtain ⟨n,rfl⟩ := h
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma Grid.pos {s : ℝ} (h : Grid s) : 0 < s := zero_lt_one.trans h.gt_one

/-- Laplace of a bounded remainder. -/
def Remainder (v : ℝ → ℝ) : Prop :=
  ∃ (f : ℝ → ℝ) (C : ℝ), (∀ x, |f x| ≤ C) ∧ ∀ s, Grid s → Lap s f (v s)

lemma Remainder.of_series {ι : Type*} [Countable ι]
    {v : ℝ → ℝ} (f : ι → ℝ → ℝ) (w : ι → ℝ → ℝ) {b : ι → ℝ}
    (hb : Summable b) (hf : ∀ i x, |f i x| ≤ b i)
    (hw : ∀ s, Grid s → HasSum (fun i => w i s) (v s))
    (hl : ∀ s, Grid s → ∀ i, Lap s (f i) (w i s)) :
    Remainder v := by
  refine ⟨fun x => ∑' i, f i x, ∑' i, b i, fun x => ?_, fun s hs =>
    Lap.tsum hs.gt_one (hl s hs) hb (fun i x => ?_) (hw s hs)⟩
  · have h : Summable (fun i => f i x) := hb.of_norm_bounded (fun i => hf i x)
    exact (norm_tsum_le_tsum_norm h.norm).trans (h.norm.tsum_le_tsum (fun i => hf i x) hb)
  · exact (hf i x).trans (le_mul_of_one_le_right ((abs_nonneg _).trans (hf i x))
      (one_le_exp (abs_nonneg _)))

/-! ## Gamma -/

/-- Log derivative of gamma factor. Parameters c=d=1 (complex), c=1/2 d=2 (real). -/
def arch (c d s : ℝ) : ℝ :=
  (Complex.digamma (((s:ℂ) + c) / d)).re / d

lemma arch_step {c d s : ℝ} (hd : 0 < d) (h : 0 < s+c) :
    arch c d (s+d) = arch c d s + 1/(s+c) := by
  let x := (s+c)/d
  have hx : (x:ℂ) = ((s:ℂ)+c)/d := by unfold x; push_cast; rfl
  have hz (m : ℕ) : x ≠ -(m:ℝ) :=
    ((neg_nonpos.mpr (Nat.cast_nonneg m)).trans_lt (div_pos h hd)).ne'
  unfold arch
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  rw [show ((s:ℂ)+d+c)/d = x+1 by rw [hx]; field_simp; ring, ← hx,
    Complex.digamma_apply_add_one _ (fun m => by exact_mod_cast hz m),
    Complex.add_re, ← Complex.ofReal_inv, Complex.ofReal_re, add_div]
  congr 1
  unfold x
  rw [inv_div]
  field_simp

lemma kernel_telescope {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    HasSum (fun m : ℕ => 1/(c+m*d) - 1/(c+m*d+d)) (1/c) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun m => sub_nonneg.mpr ?_) _).mpr ?_
  · exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · have h : Tendsto (fun m : ℕ => 1/(c+m*d)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ c
        (tendsto_natCast_atTop_atTop.atTop_mul_const' hd))
    have e (m : ℕ) : c + m*d+d = c + ((m+1:ℕ):ℝ)*d := by push_cast; ring
    simp_rw [e, Finset.sum_range_sub', Nat.cast_zero, zero_mul, add_zero]
    simpa using h.const_sub (1/c)

lemma arch_sum {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (k : ℕ) :
    HasSum (fun m : ℕ => 1/(c+m*d) - 1/(c+m*d+k*d))
      (arch c d (k*d) - arch c d 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := kernel_telescope (by positivity : 0 < k*d+c) hd
    rw [Nat.cast_succ, add_mul, one_mul, arch_step hd (by positivity), add_sub_right_comm]
    refine (ih.add h).congr_fun fun m => ?_
    rw [show k*d+c+m*d = c+m*d+k*d by ring, ← add_assoc]
    ring

lemma summable_arch {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    Summable (fun m : ℕ => 1/(c+m*d)^2) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
    ((kernel_telescope hc hd).summable.mul_left (1/c + 1/d))
  generalize hr : c + m*d = r
  have hp : 0 < r := hr ▸ by positivity
  field_simp
  subst r
  nlinarith [show 0 ≤ (m:ℝ)*d*d by positivity]

lemma arch_remainder {c d : ℝ} (hc : 0 < c) (hd : d = 1 ∨ d = 2) :
    Remainder (fun s => arch c d s - arch c d 0) := by
  have hd' : 0 < d := by rcases hd with rfl|rfl <;> norm_num
  let r (m : ℕ) := c + m*d
  have hr (m) : 0 < r m := by unfold r; positivity
  refine Remainder.of_series (fun m x => (1-exp (-r m * |x|)) / (r m)^2)
    (fun m s => 1/r m - 1/(r m+s)) (summable_arch hc hd') ?_ ?_ ?_
  · intro m x
    have he : exp (-r m * |x|) ≤ 1 := exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hr m).le) (abs_nonneg x))
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr he) (sq_nonneg _))]
    exact div_le_div_of_nonneg_right (sub_le_self _ (exp_pos _).le) (sq_nonneg _)
  · intro s hs
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, s = k*d := by
      obtain ⟨n,rfl⟩ := hs
      rcases hd with rfl|rfl
      · exact ⟨2*(n+1), by push_cast; ring⟩
      · exact ⟨n+1, by push_cast; ring⟩
    exact arch_sum hc hd' k
  · intro s hs m
    have hs' := hs.pos
    have hm := hr m
    refine ((((Lap.one hs').sub (Lap.exponential hs' (show -r m < s by linarith))).div
      ((r m)^2))).congr ?_ ?_ ?_
    · fun_prop (disch := positivity)
    · intro x hx
      simp only [abs_of_pos (mem_Ioi.mp hx)]
    · rw [sub_neg_eq_add, add_comm s]
      field_simp
      ring

/-! ## Zeros -/

/-- Properties of a centered completion. -/
structure Spectral (X : ℂ → ℂ) (m : ℕ) : Prop where
  diff : Differentiable ℂ X
  symmetry : ∃ e : ℂ, e ≠ 0 ∧ ∀ z, X (-z) = e * X z
  zeros : ∀ z, X z = 0 → z.re = 0
  growth : SmallGrowth X
  center : analyticOrderNatAt X 0 = m

namespace Spectral

variable {X : ℂ → ℂ} {m : ℕ} (h : Spectral X m)

include h

lemma ne {z : ℂ} (hne : z.re ≠ 0) : X z ≠ 0 := fun e => hne (h.zeros z e)

lemma entire : Entire X := ⟨h.diff, 1, h.ne (by simp)⟩

lemma neg (z : ℂ) : logDeriv X (-z) = -logDeriv X z := by
  obtain ⟨e,he,hX⟩ := h.symmetry
  rw [← logDeriv_const_mul (f := X) z e he, ← funext hX, logDeriv_apply,
    logDeriv_apply, deriv_comp_neg, neg_div, neg_neg]

lemma zeros_sum {s : ℝ} (hs : 0 < s) :
    HasSum (fun r : Root X => s/(s^2 + r.val.im^2)) (logDeriv X s).re := by
  let d (R : ℝ) := h.entire.disk s (4*R)
  have hc : Tendsto d atTop atTop :=
    (h.entire.tendsto_disk _).comp (tendsto_id.const_mul_atTop (by norm_num))
  have hm : Monotone (fun A : Finset (Root X) => ∑ r ∈ A, s/(s^2 + r.val.im^2)) :=
    fun _ _ hl => Finset.sum_le_sum_of_subset_of_nonneg hl (fun _ _ _ => by positivity)
  apply (tendsto_iff_tendsto_subseq_of_monotone hm hc).mpr
  have ht := approx h.entire h.growth (a := s) (b := -s) (h.ne (by simp [hs.ne']))
    (h.ne (by simp [hs.ne']))
  rw [h.neg] at ht
  have ht' := (Complex.continuous_re.continuousAt.tendsto.comp ht).div_const 2
  rw [Complex.sub_re, Complex.neg_re, sub_neg_eq_add, add_self_div_two] at ht'
  refine ht'.congr' (Eventually.of_forall fun R => ?_)
  simp only [Function.comp_apply, Complex.re_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [Complex.inv_re, Complex.normSq_apply, h.zeros _ r.zero, ← sq]
  ring

lemma summable_zeros : Summable (fun r : Root X => 2/(r.val.im^2)) := by
  refine summable_of_isBigO (h.zeros_sum zero_lt_one).summable
    (Asymptotics.isBigO_iff.mpr ⟨4, ?_⟩)
  have hf : {r : Root X | dist r.val 0 ≤ 1}.Finite :=
    h.entire.finite (isCompact_closedBall 0 1)
  filter_upwards [hf.compl_mem_cofinite] with r hr
  have hsq : 1 < r.val.im^2 := by
    have hr' : 1 < ‖r.val‖ := by
      simpa using (not_le.mp (show ¬ dist r.val 0 ≤ 1 from hr))
    have hv := Complex.sq_norm r.val
    rw [Complex.normSq_apply, h.zeros _ r.zero] at hv
    nlinarith
  have hp : 0 < r.val.im^2 := by linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  field_simp
  rw [div_le_iff₀ hp]
  linarith

lemma center_sum (s : ℝ) :
    HasSum (fun r : Root X => if r.val = 0 then 1/s else 0) (m/s) := by
  have he : (m:ℝ)/s = ∑ r ∈ Root.atVal X 0, (if r.val = 0 then 1/s else 0) := by
    rw [Finset.sum_congr (g := fun _ => 1/s) rfl (fun r hr => ite_eq_left (Root.mem_atVal.mp hr)),
      Finset.sum_const, nsmul_eq_mul, Root.card_atVal, h.center]
    ring
  rw [he]
  exact hasSum_sum_of_ne_finset_zero (fun r hr => ite_eq_right (Root.mem_atVal.not.mp hr))


lemma zeros_remainder :
    Remainder (fun s => (logDeriv X s).re - m/s) := by
  let := h.entire.countable
  refine Remainder.of_series
    (fun (r : Root X) x => (1-cos (r.val.im*x))/(r.val.im^2))
    (fun r s => s/(s^2+r.val.im^2) - if r.val = 0 then 1/s else 0)
    h.summable_zeros ?_ (fun s hs => (h.zeros_sum hs.pos).sub (h.center_sum s)) ?_
  · intro r x
    rw [abs_div, abs_of_nonneg (sq_nonneg r.val.im)]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    rw [abs_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
    linarith [neg_one_le_cos (r.val.im*x)]
  · intro s hs r
    convert (((Lap.one hs.pos).sub (Lap.cosine hs.pos r.val.im)).div (r.val.im^2)) using 1
    have := hs.pos
    split
    · rename_i e
      rw [e, Complex.zero_im]
      norm_num
      field_simp
      ring
    · rename_i e
      rw [sub_zero]
      have hi : r.val.im ≠ 0 := fun ez => e (Complex.ext (h.zeros _ r.zero) ez)
      field_simp
      ring

end Spectral

end Conjectures.Bsd.SpineP677
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
OAI/NumberTheory/RankCircuits/Analytic/HW/Table.lean, prime powers and tone. -/

noncomputable section

namespace Conjectures.Bsd.SpineP677

open OAI.NumberTheory.RankCircuits.DirSeries OAI.NumberTheory.RankCircuits.PNT MeasureTheory Set Filter

/-- Bounded prime power readings. -/
structure Table where
  a : PP → ℝ
  bound : ∀ q, |a q| ≤ 2

namespace Table

variable (T : Table)

def coeff (q : PP) : ℂ := T.a q / q.k

lemma coeff_norm (q : PP) : ‖T.coeff q‖ ≤ 2 := by
  have hp : (1:ℝ) ≤ q.k := by exact_mod_cast q.k_pos
  simp [coeff]
  exact (div_le_self (abs_nonneg _) hp).trans (T.bound q)

lemma coeff_diff (q : PP) : diff T.coeff q = (T.a q : ℂ) * (logp q.p : ℂ) := by
  unfold diff coeff PP.y
  change _ * ((q.k * logp q.p : ℝ) : ℂ) = _
  push_cast
  have hp : (q.k : ℂ) ≠ 0 := by exact_mod_cast q.k_pos.ne'
  field_simp

lemma coeff_abs {σ : ℝ} (h : 1 < σ) : Abs T.coeff σ :=
  abs_of_bound h 2 (by norm_num) T.coeff_norm

variable (S : Set Nat.Primes)

def lo : Table where
  a := {q : PP | q.p ∈ S ∧ q.k ≤ 2}.indicator T.a
  bound q := by unfold indicator; split; exact T.bound _; norm_num

def hi : Table where
  a := {q : PP | q.p ∈ S ∧ q.k ≤ 2}ᶜ.indicator T.a
  bound q := by unfold indicator; split; exact T.bound _; norm_num


lemma split (q : PP) : (T.lo S).a q + (T.hi S).a q = T.a q := by
  simp [lo, hi]

lemma hi_abs (hS : Sᶜ.Finite) : Abs (T.hi S).coeff (2/5) := by
  have hf : {q : PP | q.p ∈ Sᶜ ∧ q.k ≤ 2}.Finite :=
    hS.prod ((Set.finite_Iic 2).preimage (Subtype.val_injective (p := fun n : ℕ => 0 < n)).injOn)
  have h : Abs (T.hi univ).coeff (2/5) := by
    refine abs_of_power_bound 3 (by norm_num) (by norm_num) 2 (by norm_num) (fun q hq => ⟨?_, coeff_norm _ _⟩)
    have hnot : ¬ q.k ≤ 2 := fun h => hq (by simp [coeff, hi, h])
    exact_mod_cast Nat.lt_of_not_ge hnot
  unfold Abs at h ⊢
  refine h.congr_cofinite ?_
  refine hf.subset ?_
  intro q hq
  contrapose! hq
  by_cases hp : q.p ∈ S
  · simp [coeff, hi, indicator, hp]
  · have hk : ¬ q.k ≤ 2 := fun hk => hq ⟨hp,hk⟩
    simp [coeff, hi, indicator, hk, not_le.mp hk]

def tone (s : ℂ) : ℂ := total (diff T.coeff) (s+1/2)

lemma tone_abs {s : ℂ} (hs : 1/2 < s.re) : Abs (diff T.coeff) (s+1/2).re := by
  obtain ⟨u,hu,h⟩ := exists_between (show 1 < (s+1/2).re by simp; linarith)
  exact (T.coeff_abs hu).diff h

lemma tone_split {s : ℂ} (hs : 1/2 < s.re) :
    (T.lo S).tone s + (T.hi S).tone s = T.tone s := by
  refine (((T.lo S).tone_abs hs).hasSum.add ((T.hi S).tone_abs hs).hasSum).unique ?_
  refine ((T.tone_abs hs).hasSum).congr_fun (fun q => ?_)
  simp only [term, coeff_diff, ← add_mul, ← Complex.ofReal_add, split]

lemma hi_tone_diff (hS : Sᶜ.Finite) {s : ℂ} (hs : 0 ≤ s.re) :
    DifferentiableAt ℂ (T.hi S).tone s := by
  have ha := (T.hi_abs S hS).diff (show (2:ℝ)/5 < 9/20 by norm_num)
  have h : 9/20 < (s+1/2).re := by simp; linarith
  exact (ha.hasDerivAt h).differentiableAt.comp s (differentiableAt_id.add_const _)

def ampl (q : PP) : ℝ := T.a q * logp q.p * Real.exp (-q.y/2)

lemma ampl_term (s : ℂ) (q : PP) :
    (T.ampl q : ℂ) * Complex.exp (-s*q.y) = term (diff T.coeff) (s+1/2) q := by
  rw [ampl, term, coeff_diff]
  push_cast
  rw [mul_assoc, ← Complex.exp_add, show -(q.y : ℂ)/2 + -s*q.y = -(s+1/2)*q.y by ring]

end Table
end Conjectures.Bsd.SpineP677
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
OAI/NumberTheory/BSD/RADCOM/C09/Energy/Formula.lean. -/

noncomputable section

open Real MeasureTheory Filter Set
open scoped Topology

namespace Conjectures.Bsd.SpineP677

open Conjectures.Bsd.SeedC07 (logPrime)
open OAI.NumberTheory.RankCircuits.DirSeries

/-- Full prime power ramp transform. -/
def transform (A : PP → ℝ) (x : ℝ) :=
  ∑' q, A q * max (x-q.y) 0

lemma transform_summable (A : PP → ℝ) (x : ℝ) :
    Summable (fun q => A q * max (x-q.y) 0) := by
  refine summable_of_ne_finset_zero (s := through x) fun q hq => ?_
  rw [max_eq_right (sub_nonpos.mpr (not_le.mp (mem_through.not.mp hq)).le), mul_zero]

lemma ampl_sum (T : Table) {s : ℝ} (h : Abs (diff T.coeff) ((s:ℂ)+1/2).re) :
    HasSum (fun q => T.ampl q * exp (-s*q.y)) (T.tone s).re := by
  refine (Complex.reCLM.hasSum h.hasSum).congr_fun fun q => ?_
  rw [← T.ampl_term, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  rfl

lemma transform_lap (T : Table) {s : ℝ} (hs : 1 < s) :
    Lap s (transform T.ampl) (T.tone s).re := by
  refine Lap.tsum hs (fun q =>
    (Lap.ramp (by linarith : 0 < s) q.y_pos.le).const_mul (T.ampl q))
    ((ampl_sum T (s := 1) (T.tone_abs (by norm_num))).summable.abs)
    ?_ (ampl_sum T (T.tone_abs (by simpa using (by linarith : 1/2 < s))))
  intro q x
  rw [abs_mul, abs_of_nonneg (le_max_right (x-q.y) 0), abs_mul,
    abs_of_pos (exp_pos (-1*q.y)), mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_left (max_le ?_ (exp_pos _).le) (abs_nonneg _)
  exact le_trans (by linarith [le_abs_self x]) (add_one_le_exp _)

def polar (x : ℝ) := 4 * (exp (x/2) + exp (-x/2))

def poles (s : ℝ) := 1/(s-1/2) + 1/(s+1/2)

lemma polar_abs (x : ℝ) : polar |x| = polar x := by
  rcases abs_choice x with e|e
  · rw [e]
  · rw [polar,e,neg_neg,add_comm]; rfl

lemma polar_lap {s : ℝ} (hs : 1 < s) :
    Lap s (fun x => polar x - 8) (poles s) := by
  have p : 0 < s := by linarith
  have p₁ : 0 < s-1/2 := by linarith
  have p₂ : 0 < s+1/2 := by linarith
  convert ((((Lap.exponential p (show 1/2 < s by linarith)).add
      (Lap.exponential p (show -(1/2) < s by linarith))).const_mul 4).sub
      ((Lap.one p).const_mul 8)) using 1
  · ext x
    unfold polar
    ring_nf
  · rw [poles, sub_neg_eq_add]
    have : 0 < s*2-1 := by linarith
    field_simp
    ring

lemma Coarse.add {f g : ℝ → ℝ} (hf : Coarse f) (hg : Coarse g) :
    Coarse (fun x => f x + g x) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,h'⟩ := hg
  refine ⟨C+D, by positivity, fun x y => ?_⟩
  rw [add_sub_add_comm, add_mul]
  exact (abs_add_le ..).trans (add_le_add (h x y) (h' x y))

lemma Coarse.of_bounded {f : ℝ → ℝ} {C : ℝ} (h : ∀ x, |f x| ≤ C) : Coarse f := by
  have : 0 ≤ C := (abs_nonneg _).trans (h 0)
  refine ⟨C+C, by positivity, fun x y =>
    (abs_sub ..).trans ((add_le_add (h x) (h y)).trans ?_)⟩
  exact le_mul_of_one_le_right (by positivity) (by simp)

lemma coarse_linear_abs (b : ℝ) : Coarse (fun x => b * |x|) := by
  refine ⟨|b|, abs_nonneg _, fun x y => ?_⟩
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left
    ((abs_abs_sub_abs_le_abs_sub ..).trans (by linarith)) (abs_nonneg _)

/-- Completed log-derivative input. At positive even integers only. -/
def Completion (T : Table) (η : ℝ) (m : ℕ) : Prop :=
  ∃ (X : ℂ → ℂ) (C c d : ℝ), Spectral X m ∧ 0 < c ∧ (d = 1 ∨ d = 2) ∧
    ∀ s, Grid s →
      (T.tone s).re = C + arch c d s + η * poles s - (logDeriv X s).re


theorem coarse_full {T : Table} {η : ℝ} {m : ℕ} (h : Completion T η m) :
    Coarse (fun x => transform T.ampl |x| - η * polar x + m*x^2/2) := by
  obtain ⟨X,C,c,d,hX,hc,hd,hdx⟩ := h
  obtain ⟨f,A,hf,hf'⟩ := arch_remainder hc hd
  obtain ⟨g,B,hg,hg'⟩ := hX.zeros_remainder
  let b := C + arch c d 0
  let F (x : ℝ) :=
    b*x + f x + η*(polar x - 8) - g x - m*(x^2/2)
  have lap (s) (hs : Grid s) : Lap s F (T.tone s).re := by
    convert (((((Lap.linear hs.pos).const_mul b).add (hf' s hs)).add
      ((polar_lap hs.gt_one).const_mul η)).sub (hg' s hs)).sub
      ((Lap.square hs.pos).const_mul m) using 1
    rw [hdx s hs]
    unfold b
    ring
  have eq (x : ℝ) : transform T.ampl |x| = F |x| := by
    refine sub_eq_zero.mp (Lap.zero_of_moments
      (f := fun t => transform T.ampl t - F t) (fun n => ?_) (abs_nonneg x))
    have hs : Grid (2*((n:ℝ)+1)) := ⟨n,rfl⟩
    simpa only [sub_self] using (transform_lap T hs.gt_one).sub (lap _ hs)

  have cst : Coarse (fun _ => -(η*8)) := Coarse.of_bounded (fun _ => le_rfl)
  have cf : Coarse (fun x => f |x|) := Coarse.of_bounded (fun x => hf _)
  have cg : Coarse (fun x => -g |x|) := Coarse.of_bounded (C := B) (by simpa using fun x => hg |x|)
  convert (((coarse_linear_abs b).add cst).add cf).add cg using 1
  ext x
  rw [eq]
  unfold F
  rw [polar_abs, sq_abs]
  ring

lemma transform_sub (A B : PP → ℝ) (x : ℝ) :
    transform (A-B) x = transform A x - transform B x := by
  simpa only [transform, Pi.sub_apply, sub_mul] using
    ((transform_summable A x).tsum_sub (transform_summable B x))

lemma coarse_summable {A : PP → ℝ} (h : Summable A) :
    Coarse (fun x => transform A |x|) := by
  refine ⟨∑' q, |A q|, tsum_nonneg (fun _ => abs_nonneg _), fun x y => ?_⟩
  dsimp only [transform]
  rw [← (transform_summable A _).tsum_sub (transform_summable A _),
    ← tsum_mul_right, ← Real.norm_eq_abs]
  have hs := ((transform_summable A |x|).sub (transform_summable A |y|)).norm
  refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum ?_ (h.abs.mul_right _))
  intro q
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_abs ..).trans ?_) (abs_nonneg _)
  rw [sub_sub_sub_cancel_right]
  exact (abs_abs_sub_abs_le_abs_sub ..).trans (by linarith)

/-- Amplitude with power cutoff 2. -/
def cut (S : Set Nat.Primes) (b : Nat.Primes → ℕ → ℝ) : PP → ℝ :=
  {q : PP | q.p ∈ S ∧ q.k ≤ 2}.indicator
    (fun q => logPrime q.p * exp (-q.y/2) * b q.p q.k)


lemma transform_cut (S : Set Nat.Primes) (b : Nat.Primes → ℕ → ℝ) (x : ℝ) :
    transform (cut S b) |x| = ramps S b x := by
  rw [transform, (transform_summable ..).tsum_prod, ramps]
  let f (p : Nat.Primes) (j : ℕ) :=
    logPrime p * exp (-(j*logPrime p)/2) * b p j * max (|x| - j*logPrime p) 0
  change _ = ∑' p : S, (fun p => ∑ j ∈ Finset.Icc 1 2, f p j) p
  rw [tsum_subtype S (fun p => ∑ j ∈ Finset.Icc 1 2, f p j)]
  refine tsum_congr fun p => ?_
  rw [tsum_eq_sum (s := {1,2})]
  · rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp, show Finset.Icc (1:ℕ) 2 = {1,2} by decide,
        Finset.sum_insert (by decide), Finset.sum_singleton]
      rw [cut, indicator_of_mem, indicator_of_mem]
      · rfl
      · exact ⟨hp, le_rfl⟩
      · exact ⟨hp, by change 1 ≤ 2; decide⟩
    · rw [indicator_of_notMem hp, cut, indicator_of_notMem, indicator_of_notMem]
      · ring
      all_goals exact fun h => hp h.1
  · intro j hj
    rw [cut, indicator_of_notMem, zero_mul]
    intro h
    have h₁ : j.val ≤ 2 := h.2
    have h₂ : 0 < j.val := j.property
    apply hj
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases (show j.val = 1 ∨ j.val = 2 by clear * - h₁ h₂; omega) with e|e
    · exact Or.inl (Subtype.ext e)
    · exact Or.inr (Subtype.ext e)

/-- Agreement outside finitely many primes, through exponent two. -/
def Agrees (T : Table) (b : Nat.Primes → ℕ → ℝ) : Prop :=
  ∀ᶠ p in cofinite, ∀ j : ℕ+, j.val ≤ 2 → T.a (p,j) = b p j.val

lemma summable_correction {T : Table} {b : Nat.Primes → ℕ → ℝ} (h : Agrees T b)
    {S : Set Nat.Primes} (hS : Sᶜ.Finite) :
    Summable (cut S b - T.ampl) := by
  have hi := (ampl_sum (T.hi S) (s := 0) ((T.hi_abs S hS).diff (by norm_num))).summable
  simp only [neg_zero, zero_mul, exp_zero, mul_one] at hi
  refine hi.neg.congr_cofinite ?_
  let good := {p : Nat.Primes | ∀ j : ℕ+, j.val ≤ 2 → T.a (p,j) = b p j.val}
  have hf : {q : PP | q.p ∉ good ∧ q.k ≤ 2}.Finite :=
    (show goodᶜ.Finite from h).prod ((finite_Iic 2).preimage Subtype.val_injective.injOn)
  filter_upwards [hf.compl_mem_cofinite] with q hq
  change -((T.hi S).ampl q) = cut S b q - T.ampl q
  by_cases hs : q.p ∈ S ∧ q.k ≤ 2
  · have e : T.a q = b q.p q.k :=
      (show q.p ∈ good from by_contra fun hn => hq ⟨hn, hs.2⟩) q.2 hs.2
    have e' : (T.hi S).a q = 0 :=
      indicator_of_notMem (show q ∉ {q : PP | q.p ∈ S ∧ q.k ≤ 2}ᶜ from not_not_intro hs) T.a
    rw [Table.ampl, e', cut, indicator_of_mem (by exact hs), Table.ampl, e]
    unfold logPrime OAI.NumberTheory.RankCircuits.PNT.logp
    ring
  · have e : (T.hi S).a q = T.a q :=
      indicator_of_mem (show q ∈ {q : PP | q.p ∈ S ∧ q.k ≤ 2}ᶜ from hs) T.a
    rw [Table.ampl, e, cut, indicator_of_notMem (by exact hs), Table.ampl, zero_sub]

theorem coarse_ramps {T : Table} {η : ℝ} {m : ℕ} (h : Completion T η m)
    {b : Nat.Primes → ℕ → ℝ} (hb : Agrees T b)
    {S : Set Nat.Primes} (hS : Sᶜ.Finite) :
    Coarse (fun x => ramps S b x - η * polar x + m*x^2/2) := by
  convert (coarse_full h).add (coarse_summable (summable_correction hb hS)) using 1
  ext x
  rw [transform_sub, transform_cut]
  ring

end Conjectures.Bsd.SpineP677
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
OAI/NumberTheory/BSD/RADCOM/C09/Energy/Atlas.lean. -/

open Filter
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.Classic

namespace Conjectures.Bsd.SpineP677

open Conjectures.Bsd.SeedEC
noncomputable def tr (E : Curve) := EC.curveTrace E.integral

abbrev HasOrder (W : Curve) (a : ℕ) := BridgeLowerMega.HasOrder W.a W.b a

open Polynomial in
theorem eventually_trace {E : WeierstrassCurve ℚ} {W : Curve}
    (u : WeierstrassCurve.VariableChange ℚ) (heq : u • E = W.weier ℚ)
    {A : Atlas} (hA : ∀ p : Nat.Primes,
      (E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val) = A.poly p) :
    ∀ᶠ p in cofinite, (tr W) p = A.trace p := by
  have h : W.integral.Δ ≠ 0 := by
    rw [Curve.integral_delta]
    exact mul_ne_zero (by norm_num) W.disc
  filter_upwards [OAI.NumberTheory.RankCircuits.HW.eventually_lp h u heq] with p hp
  have hp' : A.poly p =
      1 - C ((tr W) p) * X + C (p.val : ℤ) * X^2 :=
    (hA p).symm.trans hp
  have := congrArg (fun r => r.coeff 1) hp'.symm
  simpa [Atlas.poly, coeff_X_pow] using this

theorem exists_atlas (modularity : XL.Modularity) (E : Curve) :
    ∃ A : Atlas, A.Strong ∧ ∀ᶠ p in cofinite, (tr E) p = A.trace p := by
  have hel : (E.weier ℚ).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, Curve.weier, WeierstrassCurve.map_Δ,
      Curve.integral_delta, isUnit_iff_ne_zero]
    exact Int.cast_ne_zero.mpr (mul_ne_zero (by norm_num) E.disc)
  obtain ⟨A,hA,hpoly⟩ := modularity (E.weier ℚ) hel
  exact ⟨A,hA,eventually_trace 1 (one_smul ..) hpoly⟩

end Conjectures.Bsd.SpineP677
end

section
/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
OAI/NumberTheory/BSD/RADCOM/C09/Energy/Tasks.lean. -/

/-!
# Energy tasks
-/

namespace Conjectures.Bsd.SpineP677

open Conjectures.Bsd.SeedEC

class AnalyticInput : Prop where
  ramps {W : Curve} {a : ℕ} : HasOrder W a → RampLaw (tr W) a

end Conjectures.Bsd.SpineP677
end

section
/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
OAI/NumberTheory/BSD/RADCOM/C09/Energy/EulerLog.lean. -/

noncomputable section

open Filter
open Conjectures.Bsd.SeedC07 (logPrime logPrime_pos)
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.HW OAI.NumberTheory.RankCircuits.DirSeries OAI.NumberTheory.RankCircuits.XL.Classic
open Complex
open scoped Topology ComplexConjugate

namespace Conjectures.Bsd.SpineP677.Elliptic

/-- Normalized roots of an atlas Euler factor. -/
structure Roots (A : Atlas) (p : Nat.Primes) where
  α : ℂ
  β : ℂ
  add : α + β = A.trace p / (Real.sqrt p.val)
  mul : α * β = A.det p / (p.val : ℂ)
  norm_α : ‖α‖ ≤ 1
  norm_β : ‖β‖ ≤ 1
  im (k : ℕ) : (α^k + β^k).im = 0

lemma roots (A : Atlas) (p : Nat.Primes) : Nonempty (Roots A p) := by
  let t : ℝ := A.trace p / Real.sqrt p.val
  have et : (t:ℂ) = A.trace p / (Real.sqrt p.val) := by unfold t; push_cast; rfl
  have hp : 1 ≤ (p.val:ℝ) := by exact_mod_cast p.property.pos
  have hs : 1 ≤ Real.sqrt p.val := (Real.one_le_sqrt).mpr hp
  by_cases h : A.good p
  · have ht : t^2 ≤ 4 := by
      unfold t
      rw [div_pow, Real.sq_sqrt (by positivity),
        div_le_iff₀ (by positivity)]
      exact_mod_cast A.hasse p

    let z : ℂ := ⟨t/2, Real.sqrt (1-(t/2)^2)⟩
    have hz : normSq z = 1 := by
      rw [normSq_apply, ← sq, ← sq, Real.sq_sqrt (by nlinarith : 0 ≤ 1-(t/2)^2)]
      dsimp [z]; ring
    have hzn : ‖z‖ ≤ 1 := by nlinarith [Complex.sq_norm z]
    refine ⟨z, conj z, ?_, ?_, hzn, by simpa, ?_⟩
    · rw [← et]
      apply Complex.ext <;> simp [z]
    · rw [mul_conj, hz, Atlas.det, ite_eq_left h]
      push_cast
      rw [div_self (by exact_mod_cast p.property.pos.ne')]
    · intro k
      rw [← map_pow, add_im, conj_im, add_neg_cancel]
  · refine ⟨t, 0, by rw [add_zero, et], ?_, ?_, by simp, ?_⟩
    · simp [Atlas.det, h]
    · unfold t
      rw [norm_real, Real.norm_eq_abs,
          abs_div, abs_of_pos (by positivity : 0 < Real.sqrt p.val),
          div_le_iff₀ (by positivity), one_mul]
      exact le_trans (by exact_mod_cast A.bad p h) hs
    · intro k
      rw [← ofReal_pow, ← ofReal_zero, ← ofReal_pow, ← ofReal_add]
      rfl


variable {A : Atlas} (r : ∀ p, Roots A p)

def table : Table where
  a q := ((r q.p).α^q.k + (r q.p).β^q.k).re
  bound q := by
    apply (abs_re_le_norm _).trans
    apply (norm_add_le ..).trans
    rw [norm_pow, norm_pow, show (2:ℝ) = 1+1 by norm_num]
    exact add_le_add (pow_le_one₀ (norm_nonneg _) (r _).norm_α)
      (pow_le_one₀ (norm_nonneg _) (r _).norm_β)

lemma a_eq (p : Nat.Primes) (k : ℕ+) :
    ((table r).a (p,k) : ℂ) = (r p).α^k.val + (r p).β^k.val :=
  Complex.ext rfl ((r p).im _).symm

lemma agrees {tr : Nat.Primes → ℤ} (h : tr =ᶠ[cofinite] A.trace) :
    Agrees (table r) (pairTrace tr) := by
  filter_upwards [h, A.often] with p he hp j hj
  have hm : (r p).α*(r p).β = 1 := by
    rw [(r p).mul, Atlas.det, ite_eq_left hp]
    push_cast
    exact div_self (by exact_mod_cast p.property.pos.ne')
  apply ofReal_injective
  rw [a_eq, pairTrace, he]
  have h₁ : 0 < j.val := j.property
  rcases (show j.val = 1 ∨ j.val = 2 by clear * - hj h₁; omega) with e|e
  · simp [e, (r p).add]
  · simp only [e, OfNat.ofNat_ne_one, ↓reduceIte]
    push_cast
    rw [← (r p).add]
    linear_combination -2*hm


/-- Attenuation so `jac p s = sqrt(p) * p^(-(s+1))`. -/
def jac (p : Nat.Primes) (s : ℂ) := exp (-(s+1/2)*logPrime p)

lemma jac_lt (p : Nat.Primes) {s : ℂ} (hs : 1/2 < s.re) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖z * jac p s‖ < 1 := by
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hz).trans_lt ?_
  rw [jac, norm_exp, Real.exp_lt_one_iff, mul_re, ofReal_im, ofReal_re, mul_zero, sub_zero]
  exact mul_neg_of_neg_of_pos (by simp; linarith) (logPrime_pos p)

lemma jac_eq (p : Nat.Primes) (s : ℂ) :
    jac p s = Real.sqrt p.val * (p.val:ℂ)^(-(s+1)) := by
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  have hs : Real.sqrt p.val = Real.exp (logPrime p * (1/2)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp]; rfl
  rw [jac, cpow_def_of_ne_zero (by exact_mod_cast hp.ne'), hs, ofReal_exp, ← exp_add,
    ofReal_mul, show log (p.val:ℂ) = logPrime p by
      rw [logPrime, ofReal_log hp.le, ofReal_natCast]]
  push_cast
  congr 1
  ring


open Polynomial in
lemma poly (p : Nat.Primes) (s : ℂ) :
    (A.poly p).eval₂ (Int.castRingHom ℂ) ((p.val:ℂ)^(-(s+1))) =
      (1-(r p).α * jac p s) * (1-(r p).β * jac p s) := by
  have hp : (p.val:ℂ) ≠ 0 := by exact_mod_cast p.property.pos.ne'
  have hs : (Real.sqrt p.val:ℂ)^2 = (p.val:ℂ) := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ (p.val:ℝ))
  have hs' : (Real.sqrt p.val:ℂ) ≠ 0 := pow_ne_zero_iff (by decide : 2 ≠ 0) |>.mp (hs ▸ hp)
  calc
    _ = 1 - ((r p).α + (r p).β) * jac p s + ((r p).α * (r p).β) * jac p s ^ 2 := by
      rw [(r p).add, (r p).mul, jac_eq, mul_pow, hs, ← mul_assoc,
        div_mul_cancel₀ _ hs', ← mul_assoc (_ / (p.val:ℂ)), div_mul_cancel₀ _ hp]
      simp only [Atlas.poly, eval₂_pow, eval₂_mul, eval₂_C, eval₂_add, eval₂_sub,
        eval₂_one, eval₂_X]
      rfl
    _ = _ := by ring

lemma logsum {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ+ => z^k.val / k.val) (-log (1-z)) := by
  -- As in RankCircuits.Analytic.HW.Euler
  refine (Function.Injective.hasSum_iff (g := fun k : ℕ+ => k.val)
    Subtype.val_injective ?_).mpr (hasSum_taylorSeries_neg_log hz)
  rintro (_|n) hn
  · simp
  · exact False.elim (hn ⟨⟨_, n.succ_pos⟩, rfl⟩)


variable {E : WeierstrassCurve ℚ}
  (he : ∀ p : Nat.Primes,
    let : Fact (Nat.Prime p.val) := ⟨p.property⟩
    (E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val) = A.poly p)

include he in
lemma local_eq (p : Nat.Primes) {s : ℂ} (hs : 1/2 < s.re) :
    localFactor E (s+1) p =
      exp (∑' k, term (table r).coeff (s+1/2) (p,k)) := by
  have ha := jac_lt p hs (r p).norm_α
  have hb := jac_lt p hs (r p).norm_β
  have hn {z : ℂ} (h : ‖z‖ < 1) : 1-z ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at h)
  unfold localFactor
  dsimp only
  specialize he p
  rw [he, poly r,
    (logsum ha |>.add (logsum hb) |>.congr_fun (g := fun k => term (table r).coeff
      (s+1/2) (p,k)) ?_).tsum_eq, exp_add, exp_neg, exp_neg,
    exp_log (hn ha), exp_log (hn hb), mul_inv]
  intro k
  rw [term, Table.coeff, a_eq, show PP.y (p,k) = k.val * logPrime p from rfl,
    ofReal_mul, ofReal_natCast,
    show -(s+1/2)*((k.val:ℂ)*logPrime p) = k.val*(-(s+1/2)*logPrime p) by ring,
    exp_nat_mul, jac, mul_pow, mul_pow, show PP.k (p,k) = k.val from rfl]
  ring


variable {L : ℂ → ℂ}

include he in
lemma euler (h : Euler E L) {s : ℂ} (hs : 1/2 < s.re) :
    L (s+1) = exp (total (table r).coeff (s+1/2)) := by
  apply (h _ (by simp; linarith : 3/2 < (s+1).re)).unique
  have ha := ((table r).coeff_abs (show 1 < (s+1/2).re by simp; linarith)).sum
  rw [total, ha.tsum_prod]
  unfold HasProd
  simp_rw [local_eq r he _ hs, ← Complex.exp_sum]
  exact (continuous_exp.tendsto _).comp ha.prod.hasSum

include he in
theorem logarithm (h : Euler E L)
    {tr : Nat.Primes → ℤ} (ht : tr =ᶠ[cofinite] A.trace) :
    ∃ T : Table, Agrees T (pairTrace tr) ∧
      ∀ s : ℂ, 1/2 < s.re → L (s+1) ≠ 0 ∧ logDeriv L (s+1) = -T.tone s := by
  let r := fun p => (roots A p).some
  refine ⟨table r, agrees r ht, fun s hs => ?_⟩
  have hh := euler r he h hs
  have hne : L (s+1) ≠ 0 := hh.trans_ne (exp_ne_zero _)
  refine ⟨hne, ?_⟩
  obtain ⟨u,hu,hu'⟩ := exists_between (show 1 < (s+1/2).re by simp; linarith)
  have hd : HasDerivAt (fun z => total (table r).coeff (z+1/2)) (-(table r).tone s) s := by
    simpa only [Table.tone, mul_one] using! (((table r).coeff_abs hu).hasDerivAt hu').comp s
      ((hasDerivAt_id' s).add_const _)
  have hd' : HasDerivAt (fun z => L (z+1))
      (exp (total (table r).coeff (s+1/2)) * (-(table r).tone s)) s := by
    refine hd.cexp.congr_of_eventuallyEq ?_
    filter_upwards [(half_open (1/2)).mem_nhds hs] with z hz using euler r he h hz
  rw [logDeriv_apply, ← deriv_comp_add_const, hd'.deriv, ← hh, mul_div_cancel_left₀ _ hne]

end Conjectures.Bsd.SpineP677.Elliptic
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
OAI/NumberTheory/BSD/RADCOM/C09/Energy/Analytic.lean. -/

noncomputable section

open Filter Set
open scoped Topology

namespace Conjectures.Bsd.SpineP677

open Conjectures.Bsd.SeedEC (Curve)

namespace Elliptic

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.HW OAI.NumberTheory.RankCircuits.XL.Classic
open Cadence

section Growth

open Real MeasureTheory

lemma growth_right (f : ℝ → ℂ) {d K : ℝ}
    (hd : 0 < d) (hK : 0 ≤ K)
    (hf : ∀ᶠ x in atTop, ‖f x‖ ≤ K * exp (-d*x))
    (hn : mellin f 0 ≠ 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re →
      ‖mellin f (s+1)‖ ≤ exp (C + ε * ‖s‖^2) := by
  have hx : ∀ᶠ x : ℝ in atTop, (log x)^2 / (4*ε) ≤ d/2*x := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop 2 zero_lt_one).bound
      (by positivity : 0 < 4*ε*(d/2)), eventually_ge_atTop 0] with x hx hx'
    norm_num [Real.norm_eq_abs, abs_of_nonneg hx'] at hx
    rw [div_le_iff₀ (by positivity)]
    linarith

  obtain ⟨X,hX⟩ := eventually_atTop.1
    ((eventually_gt_atTop 0).and (hf.and hx))
  have hXp := (hX X le_rfl).1
  let G (x : ℝ) := (x:ℂ)^(0-1:ℂ) • f x
  have hG : IntegrableOn G (Ioi 0) := by
    by_contra h
    exact hn (integral_undef h)
  let D := exp ((log X)^2 / (4*ε))
  let g (x : ℝ) := D * X * ‖G x‖ + K * exp (-(d/2)*x)
  have hg : IntegrableOn g (Ioi 0) :=
    (hG.norm.const_mul _).add ((integrableOn_exp_mul_Ioi
      (show -(d/2)<0 by linarith) _).const_mul _)
  have hD : 0 < D := exp_pos _
  refine ⟨∫ x in Ioi (0:ℝ), g x, fun s hs => ?_⟩
  rw [exp_add]
  have le_exp (a : ℝ) : a ≤ exp a := by linarith [add_one_le_exp a]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_exp _) (exp_pos _).le)
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le (hg.mul_const _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [mem_Ioi] at hx
  rw [norm_smul, add_sub_cancel_right,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, rpow_def_of_pos hx]

  have young (L : ℝ) :
      exp (L*s.re) ≤ exp (L^2/(4*ε)) * exp (ε*‖s‖^2) := by
    rw [← exp_add, exp_le_exp]
    have hle : ε*s.re^2 ≤ ε*‖s‖^2 := by gcongr; exact Complex.re_le_norm _
    refine le_trans ?_ (add_le_add le_rfl hle)
    rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (L - 2*ε*s.re)]
  unfold g
  rw [add_mul]
  rcases le_total x X with h|h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have hf' : ‖f x‖ ≤ X * ‖G x‖ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h (norm_nonneg _))
      simp [G, Complex.cpow_neg, abs_of_pos hx, hx.ne']
    have hey : exp (log x * s.re) ≤ D * exp (ε*‖s‖^2) :=
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (log_le_log hx h) hs)).trans (young _)
    refine (mul_le_mul hey hf' (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    ring
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    obtain ⟨-,hb,hb'⟩ := hX x h
    have hey : exp (log x * s.re) ≤ exp (d/2*x) * exp (ε*‖s‖^2) :=
      (young _).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hb') (exp_pos _).le)
    refine (mul_le_mul hey hb (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [show -(d/2)*x = d/2*x + -d*x by ring, exp_add]
    ring

lemma growth {N : ℕ} [NeZero N]
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2)
    (hn : completed f 0 ≠ 0)
    (hsym : ∀ s, ‖completed f (2-s)‖ = ‖completed f s‖) :
    Conjectures.Bsd.SpineP677.SmallGrowth (fun s => completed f (s+1)) := by
  obtain ⟨c,hc,h⟩ := CuspFormClass.exp_decay_atImInfty' f
  have hN := NeZero.pos N
  have hd : 0 < √N := by positivity
  obtain ⟨K,hK,hb⟩ := (h.comp_tendsto (ray_top hd)).exists_pos
  have hf : ∀ᶠ x in atTop, ‖f (ray (√N) x)‖ ≤ K * exp (-(c / √N) * x) := by
    filter_upwards [eventually_gt_atTop 0, hb.bound] with x hx h
    simpa only [Function.comp_apply, ray_im hd hx, show -c * (x / √N) = -(c / √N) * x by ring,
      Real.norm_of_nonneg (exp_pos _).le] using h
  intro ε he
  obtain ⟨C,hC⟩ := growth_right _ (div_pos hc hd) hK.le hf hn he
  refine ⟨C, fun s => ?_⟩
  rcases le_total 0 s.re with hs|hs
  · exact hC s hs
  · rw [← hsym, show 2-(s+1) = -s+1 by ring, ← norm_neg s]
    exact hC (-s) (by simpa)

end Growth

lemma unique {E : WeierstrassCurve ℚ} {L Q : ℂ → ℂ}
    (hL : IsLFunction E L) (hQ : IsLFunction E Q) : L = Q := by
  have hu : L =ᶠ[𝓝 (2:ℂ)] Q := by
    filter_upwards [(DirSeries.half_open (3/2)).mem_nhds
      (show 3/2 < (2:ℂ).re by norm_num)] with s hs
    exact (hL.2 s hs).unique (hQ.2 s hs)
  have he := (hL.1.differentiableOn.analyticOnNhd isOpen_univ)
    |>.eqOn_of_preconnected_of_eventuallyEq
      (hQ.1.differentiableOn.analyticOnNhd isOpen_univ)
      isPreconnected_univ (mem_univ _) hu
  exact funext fun _ => he (mem_univ _)

open OAI.NumberTheory.Transcendence.MixedTate.Modular UpperHalfPlane in
/-- As RankCircuits.XL.Classic.Completion, retaining growth of the
particular Mellin completion. -/
lemma exists_small {A : Atlas} (ha : A.Strong) {E : WeierstrassCurve ℚ}
    (he : ∀ p : Nat.Primes,
      (E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val) = A.poly p)
    (hr : EllipticRH E)
    {L : ℂ → ℂ} (hL : IsLFunction E L) :
    ∃ Λ, IsCompletion E L Λ ∧
      Conjectures.Bsd.SpineP677.SmallGrowth (fun s => Λ (s+1)) := by
  obtain ⟨N, hn⟩ := ha
  let : NeZero N := ⟨hn.pos.ne'⟩
  obtain ⟨f, hs, hfr⟩ := hn.cusp
  change Score f A.tune at hs
  obtain ⟨w, hw, hw'⟩ : ∃ w : ℂ, (w = 1 ∨ w = -1) ∧ fricke N f = -w • (f : ℍ → ℂ) := by
    rcases hfr with hf|hf
    · exact ⟨-1, Or.inr rfl, by simpa using hf⟩
    · exact ⟨1, Or.inl rfl, by simpa using hf⟩
  obtain ⟨hd, hf⟩ := fe (by rcases hw with rfl|rfl <;> simp) hw'
  have hQ : IsLFunction E (plain f) := by
    refine ⟨plain_diff hd, fun s hσ => ?_⟩
    rw [plain_eq hs hσ]
    unfold OAI.NumberTheory.RankCircuits.HW.localFactor
    simp_rw [he]
    exact A.euler hσ
  have hc : IsCompletion E L (completed f) := by
    refine ⟨hL, hd, ⟨N, hn.pos, fun s hσ => ?_⟩, w, hw, hf⟩
    rw [unique hL hQ, ← scale_eq]
    exact plain_complete hσ
  refine ⟨_, hc, growth f (fun h => ?_) (fun s => ?_)⟩
  · have := hr _ _ hc 0 h
    simp at this
  · rw [hf]
    rcases hw with rfl|rfl <;> simp

open Complex

def factor (c z : ℂ) : ℂ := exp (c*z) * Gamma z

lemma gamma_diff {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ Gamma z := by
  refine differentiableAt_Gamma z (fun m he => ?_)
  rw [he, neg_re, natCast_re] at hz
  exact (neg_nonpos.mpr (Nat.cast_nonneg m)).not_gt hz

lemma factor_analytic (c : ℂ) : AnalyticOnNhd ℂ (factor c) {z | 0 < z.re} := by
  refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) (DirSeries.half_open _)
  exact (DifferentiableAt.mul (by fun_prop) (gamma_diff hz)).differentiableWithinAt

lemma factor_ne (c : ℂ) {z : ℂ} (hz : 0 < z.re) : factor c z ≠ 0 :=
  mul_ne_zero (exp_ne_zero _) (Gamma_ne_zero_of_re_pos hz)

lemma factor_log (c : ℂ) {z : ℂ} (hz : 0 < z.re) :
    logDeriv (factor c) z = c + digamma z := by
  have hd := ((hasDerivAt_id' z).const_mul c).cexp
  unfold factor
  erw [logDeriv_mul (f := fun x => exp (c*x)) z (exp_ne_zero _) (Gamma_ne_zero_of_re_pos hz)
      hd.differentiableAt (gamma_diff hz),
    logDeriv_apply, hd.deriv, mul_div_cancel_left₀ _ (exp_ne_zero _), mul_one,
    digamma_def]

variable {E : WeierstrassCurve ℚ} {L Λ : ℂ → ℂ}


lemma normalization (hc : IsCompletion E L Λ) :
    ∃ c, ∀ z : ℂ, 0 < z.re → Λ =ᶠ[𝓝 z] factor c * L := by
  obtain ⟨N,hn,h⟩ := hc.2.2.1
  refine ⟨-log ((2*Real.pi / Real.sqrt N : ℝ) : ℂ), fun z hz => ?_⟩
  have hne : ((2*Real.pi / Real.sqrt N : ℝ) : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero]
    positivity
  filter_upwards [(DirSeries.half_open 0).mem_nhds hz] with s hs
  rw [Pi.mul_apply, h s hs, factor, ← scale_eq, scale,
    cpow_def_of_ne_zero hne, mul_neg, neg_mul]

lemma spectral (hr : EllipticRH E) (hc : IsCompletion E L Λ)
    (hg : Conjectures.Bsd.SpineP677.SmallGrowth (fun s => Λ (s+1)))
    {a : ℕ} (ho : analyticOrderAt L 1 = (a : ℕ∞)) :
    Spectral (fun s => Λ (s+1)) a where
  diff := hc.2.1.comp (differentiable_id.add_const _)
  symmetry := by
    obtain ⟨w,hw,h⟩ := hc.2.2.2
    refine ⟨w, by rcases hw with rfl|rfl <;> simp, fun s => ?_⟩
    rw [show -s+1 = 2-(s+1) by ring, h]
  zeros s hs := by simpa using hr _ _ hc (s+1) hs
  growth := hg

  center := by
    obtain ⟨c,hc'⟩ := normalization hc
    have hs : 0 < (1:ℂ).re := by simp
    have hf := factor_analytic c 1 hs
    have hL := (hc.1.1.differentiableOn.analyticOnNhd isOpen_univ) 1 (mem_univ _)
    change analyticOrderNatAt (Λ ∘ (fun s => s+1)) 0 = _
    rw [analyticOrderNatAt, analyticOrderAt_comp_of_deriv_ne_zero (by fun_prop) (by simp),
      zero_add, analyticOrderAt_congr (hc' _ hs), analyticOrderAt_mul hf hL,
      hf.analyticOrderAt_eq_zero.mpr (factor_ne c hs), zero_add, ho,
      ENat.toNat_natCast]

lemma complete {T : Table}
    (ht : ∀ s : ℂ, 1/2 < s.re → L (s+1) ≠ 0 ∧ logDeriv L (s+1) = -T.tone s)
    (hc : IsCompletion E L Λ) {a : ℕ} (h : Spectral (fun s => Λ (s+1)) a) :
    Completion T 0 a := by
  obtain ⟨c,hc'⟩ := normalization hc
  refine ⟨_, c.re, 1, 1, h, zero_lt_one, Or.inl rfl, fun s hs => ?_⟩
  have hz : 0 < ((s:ℂ)+1).re := by simp; linarith [hs.gt_one]
  obtain ⟨hn,hd⟩ := ht s (by simpa using (by linarith [hs.gt_one] : (1:ℝ)/2 < s))

  have hdx : logDeriv (fun s => Λ (s+1)) s = c + digamma ((s:ℂ)+1) - T.tone s := by
    rw [logDeriv_apply, deriv_comp_add_const, (hc' _ hz).deriv_eq,
      (hc' _ hz).self_of_nhds, ← logDeriv_apply]
    change logDeriv (fun z => factor c z * L z) _ = _
    erw [logDeriv_mul _ (factor_ne c hz) hn
      (factor_analytic c _ hz).differentiableAt (hc.1.1 _), factor_log c hz, hd, sub_eq_add_neg]
  rw [hdx, arch]
  simp


theorem bound_of_ellipticRH (hm : XL.Modularity)
    (rh : ∀ E : WeierstrassCurve ℚ, E.IsElliptic → EllipticRH E)
    {W : Curve} {a : ℕ} (h : HasOrder W a)
    (S : Set Nat.Primes) (hS : Sᶜ.Finite) :
    Coarse (fun x => ramps S (pairTrace (tr W)) x + a * x^2 / 2) := by
  obtain ⟨E,hE,u,hu,L,hL,ho⟩ := h
  change IsLFunction E L at hL
  obtain ⟨A,ha,he⟩ := hm E hE
  have hr := rh E hE
  obtain ⟨Λ,hc,hg⟩ := exists_small ha he hr hL
  obtain ⟨T,hb,ht⟩ := logarithm he hL.2 (eventually_trace (W := W) u hu he)
  have hspec := spectral hr hc hg ho
  simpa only [zero_mul, sub_zero] using coarse_ramps (complete ht hc hspec) hb hS

theorem bound (hm : XL.Modularity) (har : Arithmetic)
    {W : Curve} {a : ℕ} (h : HasOrder W a)
    (S : Set Nat.Primes) (hS : Sᶜ.Finite) :
    Coarse (fun x => ramps S (pairTrace (tr W)) x + a * x^2 / 2) :=
  bound_of_ellipticRH hm (fun E he => (har E he).2.1) h S hS

end Elliptic

end Conjectures.Bsd.SpineP677
end
end
