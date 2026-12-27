import Conjectures.TriangleLogSaving.Dm02Loglog.Dm02ScaleCapacity

/-! 在立方跨度内，等差数列构造的单表长度上界常数可任意接近 exp(-γ)/4。 -/

open Finset Real Filter Topology
namespace DM02
noncomputable section

variable {c δ : ℝ}

private theorem capacity_slack (hc : eulerFactor/4 < c) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ (1/2+δ)*(eulerFactor/2+δ)+δ < c := by
  let f := fun x : ℝ => (1/2+x)*(eulerFactor/2+x)+x
  have hf : Continuous f := by unfold f; fun_prop
  have ht : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (f 0)) := hf.continuousWithinAt
  have hh : f 0 < c := by unfold f; linarith
  have hs : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < x ∧ x ≤ 1/2 ∧ f x < c := by
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds,
      ht.eventually_lt_const hh] with x hx hx' he
    exact ⟨hx,hx'.le,he⟩
  exact hs.exists

theorem upper_mertens (hc : eulerFactor/4 < c) :
    ∀ᶠ D : ℕ in atTop, ∃ A B, Pair D (D^3) A B ∧ A.card = B.card ∧
      (A.card:ℝ)*log (log D) ≤ c*D^2 := by
  obtain ⟨δ,hδ,hu,hs⟩ := capacity_slack hc
  have he : 0 < δ/8 := by positivity
  have hr := pool_cost_asymptotic he (by linarith)
    (show eulerFactor/2 < eulerFactor/2+δ by linarith)
  filter_upwards [scale_capacity hδ hu,hr,loglogD_top.eventually_ge_atTop 0,
    loglog_vs_sqrt hδ,eventually_ge_atTop 1] with D h hp hl hl' hd
  obtain ⟨A,B,hab,hk,hA⟩ := h
  refine ⟨A,B,hab,hk,?_⟩
  have hD : (1:ℝ) ≤ D := by exact_mod_cast hd
  have ht : √(D:ℝ) ≤ (D:ℝ)^2 := by
    have hsq : (D:ℝ) ≤ (D:ℝ)^2 := by nlinarith
    exact (Real.sqrt_le_iff.mpr ⟨by positivity,hsq⟩).trans hsq
  have h1 := mul_le_mul_of_nonneg_left hp (show 0 ≤ 1/2+δ by positivity)
  have h2 := mul_le_mul_of_nonneg_right hA hl
  have h3 := mul_le_mul_of_nonneg_left ht hδ.le
  linarith [mul_le_mul_of_nonneg_right hs.le (sq_nonneg (D:ℝ))]

theorem upper_mertens_div (hc : exp (-eulerMascheroniConstant)/4 < c) :
    ∀ᶠ D : ℕ in atTop, ∃ A B, Pair D (D^3) A B ∧ A.card = B.card ∧
      (A.card:ℝ) ≤ c*D^2/log (log D) := by
  filter_upwards [upper_mertens hc,loglogD_top.eventually_gt_atTop 0] with D h hl
  obtain ⟨A,B,hp,hk,hA⟩ := h
  exact ⟨A,B,hp,hk,(le_div_iff₀ hl).mpr hA⟩

end
end DM02
