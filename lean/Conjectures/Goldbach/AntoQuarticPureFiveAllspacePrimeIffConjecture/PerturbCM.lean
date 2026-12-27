import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.SamplingCM
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Adapted from lllpoiuy, AgfHighdegZzetaNineAllspaceBinaryConjecture (daf065f678).

/- Uniform control of the logarithmic preimage of a small perturbation. -/

open Finset Metric Filter
open scoped Classical Topology
noncomputable section
namespace Quartic5.LogGrid
open Semi
variable {r : ℝ} {v : Space}

lemma chart_lower (hr : tiny r) (hv : solid v) :
    ∃ b > 0, ∀ x : Space, ‖x‖ ≤ 2000*r → ∀ i : Places, b ≤ ‖pointsAt (chart v x) i‖ := by
  have h : ∀ᶠ b : ℝ in 𝓝[>] 0, ∀ i, b < ‖pointsAt v i‖ / 2 :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (half_pos (norm_pos_iff.mpr (coords_ne hv i))))
  obtain ⟨b,hb,hl⟩ := (Eventually.and (show ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b from self_mem_nhdsWithin) h).exists
  refine ⟨b,hb,?_⟩
  intro x hx i
  have hc : ‖coords (evaluate (pilot x) - 1)‖ < 1 / 10 := by
    rw [coords_norm]
    exact hr.close x hx
  have hu := (norm_le_pi_norm _ i).trans_lt hc
  rw [map_sub,coords_one] at hu
  rw [Pi.sub_apply,Pi.one_apply] at hu
  have ht := norm_sub_norm_le (1 : ℂ) (coords (evaluate (pilot x)) i)
  rw [show ‖(1:ℂ)‖ = 1 by simp,norm_sub_rev] at ht
  have hm : 1/2 ≤ ‖coords (evaluate (pilot x)) i‖ := by linarith only [ht,hu]
  rw [pointsAt_val,chart,ev_times,coords_mul,Pi.mul_apply,norm_mul]
  exact (hl i).le.trans (by rw [div_eq_mul_one_div]; exact
    mul_le_mul_of_nonneg_left hm (norm_nonneg _))

lemma perturb_chart (hr : tiny r) (hv : solid v) :
    ∃ L : ℝ, 0 < L ∧ ∃ d > 0, ∀ ε ∈ Set.Ioc (0:ℝ) d,
      ∀ x : Space, ‖x‖ ≤ 2000*r → ∀ y : Space, dist y (chart v x) < ε+ε →
      ∃ u : Space, chart v u = y ∧ ‖u-x‖ ≤ L*ε := by
  obtain ⟨C,hc,hf,hg⟩ := evLipschitz
  obtain ⟨b,hb,hl⟩ := chart_lower hr hv
  have hc' : 0 < C := zero_lt_one.trans_le hc
  refine ⟨C*(3/2)*(2*C/b),by positivity,b/(4*C),by positivity,?_⟩
  intro ε hε x hx y hy
  let z := chart v x
  let w : Places → ℂ := fun i => pointsAt (y-z) i / pointsAt z i
  have hε' := hε.1
  have hsmall : 2*C/b*ε ≤ 1/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hb]
    linarith only [(le_div_iff₀ (by positivity : 0 < 4*C)).mp hε.2]
  have hw (i : Places) : ‖w i‖ ≤ 2*C/b*ε := by
    have h₁ : b ≤ ‖pointsAt z i‖ := hl x hx i
    rw [show w i = pointsAt (y-z) i / pointsAt z i from rfl,norm_div,
      div_le_iff₀ (hb.trans_le h₁)]
    have hh := (norm_le_pi_norm (coords (evaluate (y-z))) i).trans
      ((coords_norm _).trans_le (hf (y-z)))
    rw [dist_eq_norm] at hy
    have hnum : ‖pointsAt (y-z) i‖ ≤ 2*C/b*ε*b := by
      rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hb.ne']
      exact hh.trans ((mul_le_mul_of_nonneg_left hy.le hc'.le).trans_eq (by ring))
    exact hnum.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  let l : Places → ℂ := fun i => Complex.log (1+w i)
  have hlog : ‖l‖ ≤ 3/2 * (2*C/b*ε) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      (Complex.norm_log_one_add_half_le_self ((hw i).trans hsmall)).trans
        (mul_le_mul_of_nonneg_left (hw i) (by norm_num))
  let a : Target := (fun i => (l i.castSucc).re, l 2)
  have hl (i : Rank.RayAxis) : ((l i.castSucc).re:ℂ) = l i.castSucc := by
    have hwzero : (w i.castSucc).im = 0 := by
      fin_cases i <;> simp [w,pointsAt_val,coords,Complex.div_im]
    have hd := Complex.abs_re_le_norm (w i.castSucc)
    have he := (hw i.castSucc).trans hsmall
    apply Complex.ext
    · rfl
    rw [Complex.ofReal_im,eq_comm]
    change (Complex.log (1 + w i.castSucc)).im = 0
    rw [Complex.log_im,Complex.arg_eq_zero_iff,Complex.add_re,Complex.add_im,Complex.one_re,
      Complex.one_im,hwzero]
    exact ⟨by linarith only [hd,he,neg_le_abs (w i.castSucc).re],zero_add _⟩
  have ha : coords a = l := by
    funext i
    fin_cases i
    · exact hl 0
    · exact hl 1
    · rfl
  have hex (i : Places) : coords (expA a) i = Complex.exp (l i) := by
    rw [← ha]
    fin_cases i <;> simp [coords,expA]
  have hinj : Function.Injective coords := by
    intro p q he
    apply sub_eq_zero.mp
    rw [← norm_eq_zero,← coords_norm,map_sub,he,sub_self,norm_zero]
  refine ⟨x + evaluate.symm a,?_,?_⟩
  · rw [chart_add]
    apply evaluate.injective
    apply hinj
    funext i
    have hn : 1 + w i ≠ 0 := by
      intro he
      have he' : w i = -1 := by linear_combination he
      have hq := (hw i).trans hsmall
      simp [he'] at hq
      norm_num at hq
    rw [ev_chart,evaluate.apply_symm_apply,coords_mul,Pi.mul_apply,hex,
      show l i = Complex.log (1+w i) from rfl,Complex.exp_log hn]
    change pointsAt z i * (1 + pointsAt (y-z) i / pointsAt z i) = pointsAt y i
    have hz : pointsAt z i ≠ 0 := coords_ne (chart_solid hv x) i
    rw [mul_add,mul_one,mul_div_cancel₀ _ hz,map_sub,Pi.sub_apply,add_sub_cancel]
  rw [add_sub_cancel_left]
  rw [← ha,coords_norm] at hlog
  exact (hg a).trans ((mul_le_mul_of_nonneg_left hlog hc'.le).trans_eq (by ring))

end Quartic5.LogGrid
end
