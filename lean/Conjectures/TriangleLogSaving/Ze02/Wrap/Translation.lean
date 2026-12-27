import Conjectures.TriangleLogSaving.Ze02.Basic

noncomputable section
open MeasureTheory Set Filter
open scoped Real ENNReal
namespace GridStability
namespace Wrap

/- At distance below one displacement use the size bound.
   Beyond it the nearer endpoint controls the whole segment. -/
private def major (t : ℝ) : ℝ :=
  if |t| ≤ 1 then |t| ^ (-(3:ℝ)/4) else |t| ^ (-(7:ℝ)/4)

private lemma major_nonneg (t : ℝ) : 0 ≤ major t := by
  unfold major
  split <;> positivity

private lemma major_int : Integrable major := by
  have h₁ : IntegrableOn major (Icc 0 1) := by
    have h : IntegrableOn (fun x : ℝ => x ^ (-(3:ℝ)/4)) (Icc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    refine h.congr_fun (fun x hx => ?_) measurableSet_Icc
    simp only [major, abs_of_nonneg hx.1, ite_eq_left hx.2]
  have h₂ : IntegrableOn major (Ioi 1) := by
    have h := integrableOn_Ioi_rpow_of_lt (by norm_num : -(7:ℝ)/4 < -1)
      (by norm_num : (0:ℝ) < 1)
    refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hx' : 1 < x := hx
    simp only [major, abs_of_pos (by linarith : 0 < x), ite_eq_right hx'.not_ge]
  have hp : IntegrableOn major (Ici 0) := by
    apply (h₁.union h₂).mono_set
    intro x hx
    exact (le_or_gt x 1).imp (fun h => ⟨hx, h⟩) (fun h => h)
  have hn : IntegrableOn major (Iic 0) := by
    have hneg : ∀ t, major (-t) = major t := by intro t; simp [major]
    simpa only [hneg, neg_Ici, neg_zero] using hp.comp_neg
  rw [← integrableOn_univ, ← Iic_union_Ici (a := (0:ℝ))]
  exact hn.union hp

private lemma endpoint {D : ℝ → ℂ} {C : ℝ} (hc : 0 < C)
    (hd : ∀ x : ℝ, x ≠ 0 → DifferentiableAt ℝ D x)
    (hs : ∀ x : ℝ, x ≠ 0 → ‖D x‖ ≤ C * |x| ^ (-(3:ℝ)/4))
    (hb : ∀ x : ℝ, x ≠ 0 → ‖deriv D x‖ ≤ C * |x| ^ (-(7:ℝ)/4))
    {x z r : ℝ} (hr : 0 < r) (he : |x-z| = r) (hx : x ≠ 0) (hz : z ≠ 0)
    (ho : |x| ≤ |z|) :
    ‖D x - D z‖ ≤ 2*C*r^(-(3:ℝ)/4) * major (x/r) := by
  have hp := abs_pos.mpr hx
  rw [major, abs_div, abs_of_pos hr]
  split
  · have h := Real.rpow_le_rpow_of_nonpos hp ho (by norm_num : -(3:ℝ)/4 ≤ 0)
    calc
      ‖D x - D z‖ ≤ ‖D x‖ + ‖D z‖ := norm_sub_le _ _
      _ ≤ C*|x|^(-(3:ℝ)/4) + C*|x|^(-(3:ℝ)/4) :=
        (add_le_add (hs x hx) ((hs z hz).trans (mul_le_mul_of_nonneg_left h hc.le)))
      _ = _ := by
        rw [Real.div_rpow hp.le hr.le]
        have : 0 < r ^ (-(3:ℝ)/4) := by positivity
        field_simp
        ring
  · rename_i h
    have hrx : r < |x| := by
      simpa only [one_mul] using (lt_div_iff₀ hr).mp (lt_of_not_ge h)
    have hseg : ∀ t ∈ uIcc z x, |x| ≤ |t| := by
      intro t ht
      have h₅ := abs_le.mp he.le
      rcases le_total 0 x with hx' | hx'
      · rw [abs_of_nonneg hx'] at hrx ho ⊢
        have hz' : 0 ≤ z := by linarith
        rw [abs_of_nonneg hz'] at ho
        exact (le_min ho le_rfl).trans (ht.1.trans (le_abs_self t))
      · rw [abs_of_nonpos hx'] at hrx ho ⊢
        have hz' : z ≤ 0 := by linarith
        rw [abs_of_nonpos hz', neg_le_neg_iff] at ho
        exact (neg_le_neg (ht.2.trans (max_le ho le_rfl))).trans (neg_le_abs t)
    have hn : ∀ t ∈ uIcc z x, t ≠ 0 :=
      fun t ht => abs_pos.mp (hp.trans_le (hseg t ht))
    have hder : ∀ t ∈ uIcc z x, ‖deriv D t‖ ≤ C*|x|^(-(7:ℝ)/4) := by
      intro t ht
      exact (hb t (hn t ht)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hp (hseg t ht) (by norm_num)) hc.le)
    have hmain := Convex.norm_image_sub_le_of_norm_deriv_le (fun t ht => hd t (hn t ht))
      hder (convex_uIcc z x) left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, he] at hmain
    have heq : r^(-(3:ℝ)/4) = r^(-(7:ℝ)/4)*r := by
      rw [← Real.rpow_add_one hr.ne']
      norm_num
    rw [heq, Real.div_rpow hp.le hr.le]
    refine hmain.trans ?_
    have : 0 < r ^ (-(7:ℝ)/4) := by positivity
    field_simp
    nlinarith

lemma translation (C : ℝ) (hc : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ (D : ℝ → ℂ), Integrable D →
      (∀ x : ℝ, x ≠ 0 → DifferentiableAt ℝ D x) →
      (∀ x : ℝ, x ≠ 0 → ‖D x‖ ≤ C * |x| ^ (-(3:ℝ)/4)) →
      (∀ x : ℝ, x ≠ 0 → ‖deriv D x‖ ≤ C * |x| ^ (-(7:ℝ)/4)) →
      ∀ y : ℝ, (∫ x, ‖D x - D (x+y)‖) ≤ A * |y|^((1:ℝ)/4) := by
  have hnn : 0 ≤ ∫ t : ℝ, major t := integral_nonneg major_nonneg
  refine ⟨4*C*(∫ t : ℝ, major t) + 1, by positivity, ?_⟩
  intro D hi hd hs hb y
  by_cases hy : y = 0
  · simp [hy]
  have hr := abs_pos.mpr hy
  have hj := major_int.comp_div hr.ne'
  have hm := (hj.add (hj.comp_add_right y)).const_mul (2*C*|y|^(-(3:ℝ)/4))
  have ha (a : ℝ) : ∀ᵐ x : ℝ, x ≠ a := by simp [ae_iff]
  refine le_trans (integral_mono_ae (hi.sub (hi.comp_add_right y)).norm hm ?_) ?_
  · filter_upwards [ha 0, ha (-y)] with x hx hx'
    have hz : x + y ≠ 0 := by intro h; apply hx'; linarith
    rcases le_total |x| |x+y| with ho | ho
    · exact (endpoint hc hd hs hb hr (by simp) hx hz ho).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (major_nonneg _)) (by positivity))
    · change ‖D x - D (x+y)‖ ≤ _
      rw [norm_sub_rev]
      exact (endpoint hc hd hs hb hr (by simp) hz hx ho).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (major_nonneg _)) (by positivity))
  · simp only [Pi.add_apply, integral_const_mul, integral_add hj (hj.comp_add_right y),
      integral_add_right_eq_self (fun x => major (x / |y|)) y, Measure.integral_comp_div, abs_abs, smul_eq_mul]
    have hp : |y|^((1:ℝ)/4) = |y|^(-(3:ℝ)/4) * |y| := by
      rw [← Real.rpow_add_one hr.ne']
      norm_num
    rw [hp]
    linarith [show 0 ≤ |y|^(-(3:ℝ)/4) * |y| by positivity]

end Wrap
end GridStability
