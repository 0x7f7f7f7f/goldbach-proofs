import Conjectures.TriangleLogSaving.Rv01.CRowSum

noncomputable section
namespace TriangleRv01.Low
open MeasureTheory Finset Osc Real
open scoped Classical
variable {c : Case} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma vector_approx (h : c.SieveLaw) {u v : ℝ} (hu : c.Y ≤ u) (huv : u ≤ v)
    (hv : v ≤ c.H) {B : ℝ} {f : ℝ → E} (hc : Continuous f) (hb : 0 ≤ B)
    (hf : ∀ x ∈ Set.Icc u v, ‖f x‖ ≤ B)
    (hl : ∀ x ∈ Set.Icc u v, ∀ y ∈ Set.Icc u v, ‖f x - f y‖ ≤ B * |x-y|) :
    ‖(∑ r ∈ c.band u v, (r:ℝ)⁻¹ • f (Real.log r)) -
      c.density • ∫ y in Set.Icc u v, f y‖ ≤ B * Real.exp (-(60*c.Z)) := by
  let D := (∑ r ∈ c.band u v, (r:ℝ)⁻¹ • f (Real.log r)) -
      c.density • ∫ y in Set.Icc u v, f y
  change ‖D‖ ≤ _
  by_cases hD : ‖D‖ = 0
  · rw [hD]; positivity
  obtain ⟨g,hg,he⟩ := exists_dual_vector ℝ D hD
  let L := Complex.ofRealCLM.comp g
  have hL : ∀ y, ‖L y‖ ≤ ‖y‖ := by
    intro y
    change ‖(g y:ℂ)‖ ≤ _
    rw [Complex.norm_real]
    exact (g.le_opNorm y).trans_eq (by rw [hg,one_mul])
  have ht := h.approx u v hu huv hv (fun y => L (f y)) B hb
    (fun x hx => (hL _).trans (hf _ hx)) (fun x hx y hy => by
      rw [← map_sub]
      exact (hL _).trans (hl x hx y hy))
  have hn : ‖D‖ = ‖L D‖ := by
    change _ = ‖(g D:ℂ)‖
    rw [Complex.norm_real,he]
    simp
  rw [hn]
  unfold D
  rw [map_sub,map_sum,map_smul,← L.integral_comp_comm (hc.integrableOn_Icc)]
  simp only [map_smul,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
  simpa only [div_eq_inv_mul] using ht

lemma shifted_integral {u v w : ℝ} (hu : u ≤ v) (f : ℝ → E) :
    (∫ y in Set.Icc (u-w) (v-w), f (y+w)) = ∫ y in u..v, f y := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (sub_le_sub_right hu w),
    intervalIntegral.integral_comp_add_right,sub_add_cancel,sub_add_cancel]

lemma integrate_layers (e : Setup c) (h : c.SieveLaw) {u v B : ℝ}
    (hu : c.Y+c.Z ≤ u) (huv : u ≤ v) (hv : v ≤ c.H)
    {f : ℝ → E} (hc : Continuous f) (hb : 0 ≤ B)
    (hf : ∀ x ∈ Set.Icc u v, ‖f x‖ ≤ B)
    (hl : ∀ x ∈ Set.Icc u v, ∀ y ∈ Set.Icc u v, ‖f x - f y‖ ≤ B * |x-y|) :
    ‖(∑ m ∈ e.rows u v, (e.rise m)^2 • f (Real.log m)) -
        (e.mass*c.density) • ∫ y in u..v, f y‖ ≤
      e.mass * (B * Real.exp (-(60*c.Z))) := by
  rw [e.rows_sum hv f,Setup.mass,Finset.sum_mul,Finset.sum_mul,Finset.sum_smul,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
  let w := shift c k
  have hw : w ≤ c.Z := (e.layer_mem.mp hk).2
  have hv' : 0 ≤ w := shift_nn _ _
  have hm : ∀ x ∈ Set.Icc (u-w) (v-w), x+w ∈ Set.Icc u v := by
    intro x hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hh := vector_approx h (u:=u-w) (v:=v-w) (f:=fun y => f (y+w))
    (by linarith) (by linarith) (by linarith) (hc.comp (continuous_id.add continuous_const)) hb
    (fun x hx => hf _ (hm x hx))
    (fun x hx y hy => by simpa only [add_sub_add_right_eq_sub] using hl _ (hm x hx) _ (hm y hy))
  rw [shifted_integral huv] at hh
  rw [mul_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

end TriangleRv01.Low
