import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.CellsCM

-- SPDX-License-Identifier: Apache-2.0
/- Uniform control of the logarithmic preimage of a small perturbation. -/

open Finset Metric Filter
open scoped Classical Topology
noncomputable section
namespace NineCM.LogGrid
open Semi
variable {r : ℝ} {v : Space}

lemma chart_lower (hr : tiny r) (hv : solid v) :
    ∃ b > 0, ∀ x : Space, ‖x‖ ≤ 2000*r → ∀ i : Places, b ≤ ‖ev (chart v x) i‖ := by
  have h : ∀ᶠ b : ℝ in 𝓝[>] 0, ∀ i, b < ‖ev v i‖ / 2 :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (half_pos (norm_pos_iff.mpr (hv i))))
  obtain ⟨b,hb,hl⟩ := (Eventually.and (show ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b from self_mem_nhdsWithin) h).exists
  refine ⟨b,hb,?_⟩
  intro x hx i
  have hu := (norm_le_pi_norm _ i).trans_lt (hr.close x hx)
  rw [Pi.sub_apply,Pi.one_apply] at hu
  have ht := norm_sub_norm_le (1 : ℂ) (ev (pilot x) i)
  rw [show ‖(1:ℂ)‖ = 1 by simp,norm_sub_rev] at ht
  have hm : 1/2 ≤ ‖ev (pilot x) i‖ := by linarith only [ht,hu]
  rw [chart,ev_times,Pi.mul_apply,norm_mul]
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
  let w : Target := fun i => ev (y-z) i / ev z i
  have hε' := hε.1
  have hsmall : 2*C/b*ε ≤ 1/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hb]
    linarith only [(le_div_iff₀ (by positivity : 0 < 4*C)).mp hε.2]
  have hw (i : Places) : ‖w i‖ ≤ 2*C/b*ε := by
    have h₁ : b ≤ ‖ev z i‖ := hl x hx i
    rw [show w i = ev (y-z) i / ev z i from rfl,norm_div,
      div_le_iff₀ (hb.trans_le h₁)]
    have hh := (norm_le_pi_norm _ i).trans (hf (y-z))
    rw [dist_eq_norm] at hy
    have hnum : ‖ev (y-z) i‖ ≤ 2*C/b*ε*b := by
      rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hb.ne']
      exact hh.trans ((mul_le_mul_of_nonneg_left hy.le hc'.le).trans_eq (by ring))
    exact hnum.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  let l : Target := fun i => Complex.log (1+w i)
  have hlog : ‖l‖ ≤ 3/2 * (2*C/b*ε) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      (Complex.norm_log_one_add_half_le_self ((hw i).trans hsmall)).trans
        (mul_le_mul_of_nonneg_left (hw i) (by norm_num))
  refine ⟨x + ev.symm l,?_,?_⟩
  · rw [chart_add]
    apply ev.injective
    funext i
    have hn : 1 + w i ≠ 0 := by
      intro he
      have he' : w i = -1 := by linear_combination he
      have hq := (hw i).trans hsmall
      rw [he',norm_neg,show ‖(1:ℂ)‖ = 1 by simp] at hq
      norm_num at hq
    rw [ev_chart,ev.apply_symm_apply,show l i = Complex.log (1+w i) from rfl,
      Complex.exp_log hn]
    change ev z i * (1 + ev (y-z) i / ev z i) = ev y i
    have hz : ev z i ≠ 0 := chart_solid hv x i
    rw [mul_add,mul_one,mul_div_cancel₀ _ hz,map_sub,Pi.sub_apply,add_sub_cancel]
  rw [add_sub_cancel_left]
  exact (hg l).trans ((mul_le_mul_of_nonneg_left hlog hc'.le).trans_eq (by ring))

end NineCM.LogGrid
end
