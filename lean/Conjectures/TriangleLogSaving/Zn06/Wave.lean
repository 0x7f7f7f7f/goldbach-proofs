import Conjectures.TriangleLogSaving.Zn06.Mellin

/- Multiplication by 1 - 2^(-s) subtracts two dilates of the cosine wave.
   Its primitive against exp v is bounded. This yields a uniform estimate
   for large positive translates in addition to the small-argument estimate. -/
noncomputable section
open MeasureTheory
open scoped Real

namespace OneSide

def diffWave (v : ℝ) := wave v - wave (v + Real.log 2)

def primitive (v : ℝ) :=
  (Real.sin (2*π*Real.exp v) - Real.sin (4*π*Real.exp v)/2) / π

def term (U : ℝ → ℂ) (w t : ℝ) := (diffWave (w-t) : ℂ) * U t
def packet (U : ℝ → ℂ) (w : ℝ) := ∫ t, term U w t

def wt (U : ℝ → ℂ) (t : ℝ) := (Real.exp t : ℂ) * U t
def err (U : ℝ → ℂ) (t : ℝ) := |Real.exp (-t)-1| * ‖U t‖

structure Probe (U : ℝ → ℂ) (A B : ℝ) : Prop where
  cont : Continuous U
  base : Integrable U
  size : (∫ t, ‖U t‖) ≤ A
  tilt : Integrable (wt U)
  diff : Differentiable ℝ (wt U)
  der : Integrable (deriv (wt U))
  flux : (∫ t, ‖deriv (wt U) t‖) ≤ B
  error : Integrable (err U)
  small : (∫ t, err U t) ≤ A^2
  cancel : ‖∫ t, U t‖ ≤ A^2

lemma diffWave_formula (v : ℝ) :
    diffWave v = 2 * (Real.cos (2*π*Real.exp v) - Real.cos (4*π*Real.exp v)) := by
  rw [diffWave, wave, wave, Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  ring_nf

lemma diffWave_bound (v : ℝ) : |diffWave v| ≤ 8 := by
  exact (abs_sub _ _).trans ((add_le_add (wave_bounded _) (wave_bounded _)).trans (by norm_num))

lemma diffWave_mod (v w : ℝ) :
    |diffWave v - diffWave w| ≤ 12 * π * |Real.exp v - Real.exp w| := by
  have h (a : ℝ) (ha : 0 < a) :
      |Real.cos (a*Real.exp v) - Real.cos (a*Real.exp w)| ≤
        a * |Real.exp v - Real.exp w| := by
    apply (Real.abs_cos_sub_cos_le _ _).trans
    rw [← mul_sub, abs_mul, abs_of_pos ha]
  have h₂ := abs_le.mp (h (2*π) (by positivity))
  have h₄ := abs_le.mp (h (4*π) (by positivity))
  rw [diffWave_formula, diffWave_formula, abs_le]
  constructor <;> linarith

lemma diffWave_small (w : ℝ) : |diffWave w| ≤ 12 * π * Real.exp w := by
  have h := wave_small (w + Real.log 2)
  rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)] at h
  exact (abs_sub _ _).trans (by linarith [wave_small w])

lemma primitive_bound (v : ℝ) : |primitive v| ≤ 1 := by
  rw [primitive, abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos, abs_le]
  constructor <;> linarith [Real.neg_one_le_sin (2*π*Real.exp v), Real.sin_le_one (2*π*Real.exp v),
    Real.neg_one_le_sin (4*π*Real.exp v), Real.sin_le_one (4*π*Real.exp v), Real.pi_gt_three]

lemma primitive_deriv (v : ℝ) :
    HasDerivAt primitive (Real.exp v * diffWave v) v := by
  have h (r : ℝ) := ((Real.hasDerivAt_exp v).const_mul r).sin
  refine (((h (2*π)).sub ((h (4*π)).div_const 2)).div_const π).congr_deriv ?_
  rw [diffWave_formula]
  field_simp
  ring

lemma term_int {U : ℝ → ℂ} (hc : Continuous U) (hu : Integrable U) (w : ℝ) :
    Integrable (term U w) := by
  have ht : Continuous (term U w) := by unfold term diffWave wave; fun_prop
  refine (hu.norm.const_mul 8).mono' ht.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [term, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (diffWave_bound _) (norm_nonneg _)

lemma packet_bound {U : ℝ → ℂ} {A B : ℝ} (hu : Probe U A B) (w : ℝ) :
    ‖packet U w‖ ≤ 8*A := by
  apply (norm_integral_le_of_norm_le (hu.base.norm.const_mul 8)
    (f := term U w) (ae_of_all _ fun t => ?_)).trans
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hu.size (by norm_num)
  · rw [term, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (diffWave_bound _) (norm_nonneg _)

lemma packet_small {U : ℝ → ℂ} {A B : ℝ} (hu : Probe U A B) (w : ℝ) :
    ‖packet U w‖ ≤ 24 * π * Real.exp w * A^2 := by
  let c := 12 * π * Real.exp w
  have hc : 0 ≤ c := by unfold c; positivity
  have hE : ‖packet U w - (diffWave w : ℂ) * (∫ t, U t)‖ ≤ c*A^2 := by
    rw [packet, ← integral_const_mul, ← integral_sub (term_int hu.cont hu.base w) (hu.base.const_mul _)]
    apply (norm_integral_le_of_norm_le (hu.error.const_mul c) (ae_of_all _ fun t => ?_)).trans
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hu.small hc
    · dsimp only [term, err]
      rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        ← mul_assoc c]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply (diffWave_mod _ _).trans
      rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, ← mul_sub_one, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      exact (mul_assoc _ _ _).symm.le
  have hB : ‖(diffWave w : ℂ) * (∫ t, U t)‖ ≤ c*A^2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (diffWave_small w) hu.cancel (norm_nonneg _) hc
  have hn := norm_sub_norm_le (packet U w) ((diffWave w : ℂ) * (∫ t, U t))
  unfold c at *
  linarith

private lemma primitive_mul_int {U : ℝ → ℂ} (hU : Integrable U) (w : ℝ) :
    Integrable (fun t : ℝ => (primitive (w-t) : ℂ) * U t) := by
  have hp : Continuous (fun t : ℝ => (primitive (w-t) : ℂ)) := by unfold primitive; fun_prop
  refine hU.norm.mono' (hp.aestronglyMeasurable.mul hU.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (primitive_bound _)

set_option maxHeartbeats 500000 in
lemma packet_large {U : ℝ → ℂ} {A B : ℝ} (hu : Probe U A B) (w : ℝ) :
    Real.exp w * ‖packet U w‖ ≤ B := by
  let P := fun t : ℝ => (primitive (w-t) : ℂ)
  let Q := fun t => P t * wt U t
  have hd (t : ℝ) : HasDerivAt Q
      (P t * deriv (wt U) t - (Real.exp w : ℂ) * term U w t) t := by
    have hp := ((primitive_deriv (w-t)).comp t ((hasDerivAt_id' t).const_sub w)).ofReal_comp
    refine (hp.mul (hu.diff t).hasDerivAt).congr_deriv ?_
    dsimp only [P, term, wt, Function.comp_apply]
    push_cast
    rw [Complex.exp_sub]
    field_simp
    ring
  have hp := primitive_mul_int hu.der w
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd
    (hp.sub ((term_int hu.cont hu.base w).const_mul (Real.exp w : ℂ))) (primitive_mul_int hu.tilt w)
  rw [integral_sub hp ((term_int hu.cont hu.base w).const_mul _), integral_const_mul] at h
  rw [← Complex.norm_of_nonneg (Real.exp_pos w).le, ← norm_mul, packet, ← sub_eq_zero.mp h]
  refine (norm_integral_le_of_norm_le hu.der.norm (ae_of_all _ fun t => ?_)).trans hu.flux
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (primitive_bound _)

end OneSide
