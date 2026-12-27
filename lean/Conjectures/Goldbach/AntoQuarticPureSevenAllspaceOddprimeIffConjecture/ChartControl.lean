import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.Cells

-- SPDX-License-Identifier: Apache-2.0
/-!
# Local inversion in a fixed neighbourhood of the identity

The inverse function theorem gives a Lipschitz inverse at the identity.
Multiplicative translation gives a uniform bound on compact sets in a chart.
-/
noncomputable section
open MeasureTheory Filter Metric
open scoped Topology NNReal
namespace Quartic7.Semi

lemma expo_lift :
    ∃ K ε : ℝ, 0 < K ∧ 0 < ε ∧ ∀ y : Space, dist y base < ε →
      ∃ d : Space, expo d = y ∧ ‖d‖ ≤ K * dist y base := by
  let e := ContinuousLinearEquiv.refl ℝ Space
  have h : HasStrictFDerivAt expo (e : Space →L[ℝ] Space) 0 := expo_origin
  let f := h.localInverse expo e 0
  obtain ⟨C,S,hS,hL⟩ := h.to_localInverse.exists_lipschitzOnWith
  have hv : ∀ᶠ y in 𝓝 (expo 0), y ∈ S ∧ expo (f y) = y :=
    (eventually_mem_set.mpr hS).and h.eventually_right_inverse
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff_ball.mp hv
  refine ⟨C+1,ε,by positivity,hε,?_⟩
  rw [← expo_zero]
  intro y hy
  obtain ⟨hyS,hey⟩ := he y hy
  refine ⟨f y,hey,?_⟩
  have hc : dist (f y) (f (expo 0)) ≤ (C:ℝ)*dist y (expo 0) :=
    hL.dist_le_mul y hyS _ (mem_of_mem_nhds hS)
  rw [show f (expo 0) = 0 from h.localInverse_apply_image,dist_zero_right] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)

lemma expo_lipschitz :
    ∃ K ε : ℝ, 0 < K ∧ 0 < ε ∧ ∀ y : Space, ‖y‖ < ε →
      ‖expo y - base‖ ≤ K * ‖y‖ := by
  obtain ⟨C,S,hS,hL⟩ := expo_origin.exists_lipschitzOnWith
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hS
  refine ⟨C+1,ε,by positivity,hε,fun y hy => ?_⟩
  have h := hL.dist_le_mul y (he (by simpa [Metric.mem_ball] using hy)) 0 (mem_of_mem_nhds hS)
  rw [expo_zero,dist_eq_norm,dist_zero_right] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

def leftL : Space →ₗ[ℝ] (Space →L[ℝ] Space) where
  toFun := cmulCLM
  map_add' x y := by
    apply ContinuousLinearMap.ext
    intro z
    change cmul (x+y) z = cmul x z + cmul y z
    rw [cmul_comm,cmul_comm x,cmul_comm y]
    exact map_add (cmulL z) x y
  map_smul' c x := by
    apply ContinuousLinearMap.ext
    intro y
    exact smul_cmul x y c

lemma cmulCLM_cont : Continuous cmulCLM := leftL.continuous_of_finiteDimensional

lemma cmul_bound (x y : Space) : ‖cmul x y‖ ≤ ‖leftL.toContinuousLinearMap‖ * ‖x‖ * ‖y‖ :=
  ((cmulCLM x).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right (leftL.toContinuousLinearMap.le_opNorm x) (norm_nonneg y))

lemma neg_chart_inverse {v : Space} (hv : solid v) (s : Space) :
    cmul (chart (cinv v) (-s)) (chart v s) = base := by
  rw [chart_mul,cinv_cmul hv,neg_add_cancel,chart_zero]

lemma chart_lift {v : Space} (hv : solid v) :
    ∃ K ε : ℝ, 0 < K ∧ 0 < ε ∧ ∀ s ∈ square 0 2, ∀ y : Space, dist y (chart v s) < ε →
      ∃ d : Space, chart v (s+d) = y ∧ ‖d‖ ≤ K * dist y (chart v s) := by
  obtain ⟨L,e,hL,he,h⟩ := expo_lift
  let F := fun s : Space => chart (cinv v) (-s)
  have hf : Continuous F := (chart_cont _).comp continuous_neg
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp ((square_compact 0 2).image hf).isBounded
  let M := ‖leftL.toContinuousLinearMap‖ * |C| + 1
  have hM : 0 < M := by unfold M; positivity
  refine ⟨L*M,e/M,by positivity,by positivity,?_⟩
  intro s hs y hy
  have h₀ : cmul (F s) (chart v s) = base := neg_chart_inverse hv s
  have h₁ : dist (cmul (F s) y) base ≤ M * dist y (chart v s) := by
    rw [dist_eq_norm,dist_eq_norm,← h₀,← cmul_sub]
    exact (cmul_bound (F s) _).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left ((hC _ ⟨s,hs,rfl⟩).trans (le_abs_self _))
        (norm_nonneg leftL.toContinuousLinearMap)).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _))
  obtain ⟨d,hd,hd'⟩ := h _ (h₁.trans_lt ((lt_div_iff₀' hM).mp hy))
  refine ⟨d,?_,hd'.trans ?_⟩
  · rw [chart_add,chart,hd,← cmul_assoc,cmul_comm (chart v s),h₀,base_cmul]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h₁ hL.le

end Quartic7.Semi
