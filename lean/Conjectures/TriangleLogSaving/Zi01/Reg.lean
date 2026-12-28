import Conjectures.TriangleLogSaving.Zi01.Base

noncomputable section
open MeasureTheory Complex
namespace ZI

private theorem reg (z : ℂ) (s : Set ℝ) :
    AnalyticOnNhd ℝ (fun t : ℝ => 1 - z * e t) s := by
  intro t _
  have hr : AnalyticAt ℝ (fun s : ℝ => 2*Real.pi*s) t := analyticAt_const.mul analyticAt_id
  have h : AnalyticAt ℝ e t :=
    analyticAt_cexp.restrictScalars.comp
      (analyticAt_const.mul ((ofRealCLM.analyticAt _).comp hr))
  exact analyticAt_const.sub (analyticAt_const.mul h)

theorem intL (z : ℂ) : IntegrableOn (L z) (Set.Icc (0:ℝ) 1) :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
    ((reg z _).meromorphicOn.intervalIntegrable_log_norm)

theorem neL (z : ℂ) :
    ∀ᵐ t ∂volume.restrict (Set.Icc (0:ℝ) 1), 1 - z * e t ≠ 0 := by
  apply ae_restrict_le_codiscreteWithin measurableSet_Icc
  apply ((reg z (Set.Icc 0 1)).eqOn_zero_or_eventually_ne_zero_of_preconnected
    isPreconnected_Icc).resolve_left
  intro hz
  have h := hz (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp)
  have j := hz (show (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num)
  have j' : e (1/2) = -1 := by
    unfold e
    convert Complex.exp_pi_mul_I using 2
    push_cast
    ring
  simp only [e_zero, Pi.zero_apply, mul_one, sub_eq_zero] at h
  rw [← h] at j
  norm_num [j'] at j

theorem wave (f : ℝ → ℝ) (hi : IntegrableOn f (Set.Icc (0:ℝ) 1)) (m : ℕ) :
    IntegrableOn (fun t => (f t:ℂ) * e (-(m:ℝ) * t)) (Set.Icc (0:ℝ) 1) := by
  exact hi.ofReal.mul_bdd (e_cont.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => (e_norm _).le)
end ZI
