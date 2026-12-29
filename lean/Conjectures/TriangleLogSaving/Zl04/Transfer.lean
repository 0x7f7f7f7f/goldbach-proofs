import Conjectures.TriangleLogSaving.Zl04.Uniform

/- The positivity and continuity of the theta kernel use xiao-qiu-qiu's Za01.
Transfer the translate identity by absolute integration against both measures. -/
noncomputable section
open MeasureTheory Filter ZetaWindow
open scoped Real Topology

namespace PhiCone
namespace TransferAux

private theorem positive (x : ℝ) : 0 < phi x :=
  (Real.exp_pos _).trans_le (phi_lower x)

private lemma expInt : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_comp_abs (f := fun x => Real.exp (-x)), integral_exp_neg_Ioi_zero]
  norm_num

private lemma expSix : Integrable (fun x : ℝ => Real.exp (-(1/6)*|x|)) := by
  apply Integrable.of_integral_ne_zero
  have h : (∫ x : ℝ, Real.exp (-|x|)) = 2 := by
    rw [integral_comp_abs (f := fun x => Real.exp (-x)), integral_exp_neg_Ioi_zero, mul_one]
  have he : (fun x : ℝ => Real.exp (-(1/6)*|x|)) =
      fun x : ℝ => Real.exp (-|x/6|) := by
    funext x
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 6)]
    congr 1
    ring
  rw [he, Measure.integral_comp_div (fun x : ℝ => Real.exp (-|x|)), h]
  norm_num

private lemma exchange (ν : Measure ℝ) [SigmaFinite ν] (K : ℝ → ℝ → ℝ)
    (hk : Continuous (Function.uncurry K)) (hi : ∀ t, Integrable (K t) ν)
    {B : ℝ} (_hB : 0 < B)
    (hm : ∀ t, (∫ x, |K t x| ∂ν) ≤ B * Real.exp (|t|/2))
    (r : ℝ → ℝ) (hc : Continuous r)
    (hd : ∃ C : ℝ, 0 < C ∧ ∀ x, |r x| ≤ C * Real.exp (-(2/3)*|x|)) :
    Integrable (fun x => ∫ t, r t * K t x) ν ∧
    (∫ x, (∫ t, r t * K t x) ∂ν) = ∫ t, r t * (∫ x, K t x ∂ν) := by
  obtain ⟨C, hC, h⟩ := hd
  let F (t x : ℝ) := r t * K t x
  have hf : AEStronglyMeasurable (Function.uncurry F) (volume.prod ν) :=
    ((hc.comp continuous_fst).mul hk).aestronglyMeasurable
  have hfi : Integrable (Function.uncurry F) (volume.prod ν) := by
    refine (integrable_prod_iff hf).mpr ⟨ae_of_all _ (fun t => (hi t).const_mul (r t)), ?_⟩
    refine (expSix.const_mul (C*B)).mono' hf.norm.integral_prod_right' (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Function.uncurry, F, Real.norm_eq_abs, abs_mul, integral_const_mul]
    refine (mul_le_mul (h t) (hm t) (integral_nonneg fun _ => abs_nonneg _) (by positivity)).trans_eq ?_
    rw [show -(1/6)*|t| = -(2/3)*|t| + |t|/2 by ring, Real.exp_add]
    ring
  refine ⟨hfi.integral_prod_right, (integral_integral_swap hfi).symm.trans ?_⟩
  simp only [F, integral_const_mul]

private lemma lower :
    ∃ A : ℝ, 0 < A ∧ ∀ x : ℝ, Real.exp (-|x|) * A ≤
      ∫ y : ℝ, Real.exp (-|y|) * phi (x-y) := by
  have hc := phi_cont
  obtain ⟨C, _, hC⟩ := uniform
  have hphi : Integrable phi := by
    refine (expInt.const_mul C).mono' hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simpa using hC 0 x
  have hi (a : ℝ) : Integrable (fun z => Real.exp (-|a-z|) * phi z) := by
    refine hphi.bdd_mul (Continuous.aestronglyMeasurable (by fun_prop))
      (c := 1) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.mpr (abs_nonneg _)
  have h0 : Integrable (fun z => Real.exp (-|z|) * phi z) := by simpa using hi 0
  refine ⟨_, integral_pos_of_integrable_nonneg_ne_zero
    (by fun_prop) h0 (fun z => (mul_pos (Real.exp_pos _) (positive z)).le)
    (x := 0) (mul_pos (Real.exp_pos _) (positive 0)).ne', fun x => ?_⟩
  rw [← integral_sub_left_eq_self (fun y : ℝ => Real.exp (-|y|) * phi (x-y)) volume x,
    ← integral_const_mul]
  simp only [sub_sub_cancel]
  refine integral_mono (h0.const_mul _) (hi x) (fun z => ?_)
  rw [← mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [abs_sub x z])) (positive z).le

end TransferAux

open TransferAux

theorem transfer (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] (b : ℝ)
    (hs : ∀ t : ℝ, Integrable (fun x => phi (x-t)) μ ∧
      (∫ x, phi (x-t) ∂μ) = ∫ x, (Real.cosh (x/2)-b) * phi (x-t))
    (hw : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      Integrable (fun x : ℝ => (Real.cosh (x/2)-b) * phi (x-t)) ∧
      (∫ x : ℝ, |(Real.cosh (x/2)-b) * phi (x-t)|) ≤ C * Real.exp (|t|/2)) :
    Integrable (fun x : ℝ => Real.exp (-|x|)) μ ∧
    ∀ r : ℝ → ℝ, Continuous r → (∃ C : ℝ, 0 < C ∧ ∀ x, |r x| ≤ C * Real.exp (-(2/3)*|x|)) →
      let g := fun x : ℝ => ∫ y : ℝ, r y * phi (x-y)
      Integrable g μ ∧ Integrable (fun x => (Real.cosh (x/2)-b) * g x) ∧
      (∫ x, g x ∂μ) = ∫ x, (Real.cosh (x/2)-b) * g x := by
  obtain ⟨B, hB, hb⟩ := hw
  have hp := phi_cont
  have hm (t : ℝ) : (∫ x, |phi (x-t)| ∂μ) ≤ B * Real.exp (|t|/2) := by
    simp only [abs_of_pos (positive _)]
    rw [(hs t).2]
    exact (le_abs_self _).trans (abs_integral_le_integral_abs.trans (hb t).2)
  have hμ := exchange μ (fun t x => phi (x-t)) (by unfold Function.uncurry; fun_prop)
    (fun t => (hs t).1) hB hm
  constructor
  · have hdec : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ,
        |Real.exp (-|x|)| ≤ C * Real.exp (-(2/3)*|x|) := by
      refine ⟨1, one_pos, fun x => ?_⟩
      rw [one_mul, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      linarith [abs_nonneg x]
    have hi := (hμ (fun x => Real.exp (-|x|)) (by fun_prop) hdec).1
    obtain ⟨A, hA, ha⟩ := lower
    refine (hi.div_const A).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (le_div_iff₀ hA).mpr (ha x)
  intro r hc hd g
  obtain ⟨hi, he⟩ := hμ r hc hd
  obtain ⟨hw', he'⟩ := exchange volume
    (fun t x => (Real.cosh (x/2)-b) * phi (x-t)) (by unfold Function.uncurry; fun_prop)
    (fun t => (hb t).1) hB (fun t => (hb t).2) r hc hd
  have hfun : (fun x => ∫ t, r t * ((Real.cosh (x/2)-b) * phi (x-t))) =
      fun x => (Real.cosh (x/2)-b) * g x := by
    funext x
    unfold g
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t => mul_left_comm _ _ _)
  rw [hfun] at hw' he'
  refine ⟨hi, hw', he.trans (Eq.trans ?_ he'.symm)⟩
  exact integral_congr_ae (ae_of_all _ fun t => congrArg (r t * ·) (hs t).2)

end PhiCone
