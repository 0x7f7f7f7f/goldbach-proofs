import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedPeriodStable
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open MeasureTheory intervalIntegral
open scoped ContDiff

namespace P61.Base.Seed
noncomputable section

def raw (ε x : ℝ) : ℝ := expNegInvGlue (ε + x) * expNegInvGlue (ε - x)
def bump (ε x : ℝ) : ℝ := raw ε x / ∫ t, raw ε t

variable {ε : ℝ}

theorem raw_smooth (ε : ℝ) : ContDiff ℝ ∞ (raw ε) :=
  (expNegInvGlue.contDiff.comp (contDiff_const.add contDiff_id)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

theorem raw_radius (ε : ℝ) : Radius (raw ε) ε := by
  intro x hx
  apply abs_le.mpr
  constructor
  · by_contra! h
    exact hx (by rw [raw, expNegInvGlue.zero_of_nonpos (by linarith : ε+x ≤ 0), zero_mul])
  · by_contra! h
    exact hx (by rw [raw, expNegInvGlue.zero_of_nonpos (by linarith : ε-x ≤ 0), mul_zero])

theorem raw_nn (ε x : ℝ) : 0 ≤ raw ε x :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

theorem raw_pos {x : ℝ} (hx : |x| < ε) : 0 < raw ε x := by
  obtain ⟨hl, hr⟩ := abs_lt.mp hx
  exact mul_pos (expNegInvGlue.pos_of_pos (by linarith)) (expNegInvGlue.pos_of_pos (by linarith))

theorem raw_integral (hε : 0 < ε) : 0 < ∫ t, raw ε t :=
  (raw_smooth ε).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (raw_radius ε).compact (raw_nn ε) (raw_pos (x := 0) (by simpa using hε)).ne'

theorem raw_dec (hε : 0 < ε) (x y : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) :
    raw ε y ≤ raw ε x := by
  by_cases h : ε ≤ y
  · rw [raw, expNegInvGlue.zero_of_nonpos (by linarith : ε-y ≤ 0), mul_zero]
    exact raw_nn _ _
  have h₁ : 0 < ε + y := by linarith
  have h₂ : 0 < ε - y := by linarith
  have h₃ : 0 < ε + x := by linarith
  have h₄ : 0 < ε - x := by linarith
  simp only [raw, expNegInvGlue, h₁.not_ge, h₂.not_ge, h₃.not_ge, h₄.not_ge, ite_false,
    ← Real.exp_add, Real.exp_le_exp]
  field_simp
  nlinarith [mul_nonneg hε.le (show 0 ≤ y^2 - x^2 by nlinarith)]

theorem bump_smooth (ε : ℝ) : ContDiff ℝ ∞ (bump ε) := (raw_smooth ε).div_const _

theorem bump_bell (hε : 0 < ε) : Bell (bump ε) ε where
  cont := (bump_smooth ε).continuous
  even x := by
    unfold bump raw
    rw [← sub_eq_add_neg, sub_neg_eq_add, mul_comm (expNegInvGlue (ε-x))]
  radius x hx := raw_radius _ x (fun hz => hx (by rw [bump, hz, zero_div]))
  nn x := div_nonneg (raw_nn _ _) (raw_integral hε).le
  dec x y hx hy := div_le_div_of_nonneg_right (raw_dec hε x y hx hy) (raw_integral hε).le
  mass := by
    unfold bump
    rw [MeasureTheory.integral_div, div_self (raw_integral hε).ne']

theorem bump_four : Bump (bump 0.04) :=
  ⟨bump_bell (by norm_num), div_pos (raw_pos (by norm_num)) (raw_integral (by norm_num))⟩

theorem box_smooth {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (h : ℝ) :
    ContDiff ℝ ∞ (box h v) := by
  let F (x : ℝ) := ∫ t in 0..x, v t
  have hf (x : ℝ) : HasDerivAt F (v x) x :=
    integral_hasDerivAt_right (hv.continuous.intervalIntegrable 0 x)
      hv.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hv.continuous.continuousAt
  have hd : ContDiff ℝ ∞ F := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun x => (hf x).differentiableAt, ?_⟩
    rwa [show deriv F = v from funext (fun x => (hf x).deriv)]
  have he : box h v = fun x => (F (x + h/2) - F (x - h/2)) / h := by
    funext x
    unfold F box
    rw [integral_interval_sub_left (hv.continuous.intervalIntegrable _ _)
      (hv.continuous.intervalIntegrable _ _)]
  rw [he]
  exact ((hd.comp (contDiff_id.add contDiff_const)).sub
    (hd.comp (contDiff_id.sub contDiff_const))).div_const _

def cutoff : ℝ → ℝ := box 1 (bump 0.02)

theorem cutoff_spec :
    ContDiff ℝ ∞ cutoff ∧ Bell cutoff 0.52 ∧ (∀ x, period 1 cutoff x = 1) := by
  have hb := bump_bell (by norm_num : (0:ℝ) < 0.02)
  refine ⟨box_smooth (bump_smooth _) _, ?_, ?_⟩
  · unfold cutoff
    convert hb.average (h := 1) (by norm_num) using 1
    norm_num
  · intro x
    simpa [cutoff] using hb.box_period (h := 1) (by norm_num) x

theorem seed_smooth (B : Base) : ContDiff ℝ ∞ (seed B (bump 0.04)) :=
  box_smooth (box_smooth (box_smooth (bump_smooth _) _) _) _

theorem concrete_initial (B : Base) :
    B.Initial (seed B (bump 0.04)) (kernel B (seed B (bump 0.04)))
      (floorVal (bump 0.04) / 2) 0.0001 :=
  bump_four.initial B

theorem concrete_perturbed {B : Base} {u : ℝ → ℝ} (hu : Perturb B (bump 0.04) u) :
    B.Initial (seed B (bump 0.04) + u) (kernel B (seed B (bump 0.04) + u))
      (floorVal (bump 0.04) / 2) 0.0001 :=
  Perturb.initial bump_four hu

end
end P61.Base.Seed
