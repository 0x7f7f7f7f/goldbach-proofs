import Conjectures.TriangleLogSaving.Ze02.Variation.Primitive

/- A monotone primitive for inversion. On [a,b] its increase
   controls the triangle inequality deficit already present at a. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped Topology
namespace GridStability

variable {H : ℝ → ℂ} {C : ℝ}

lemma variation_diff (hi : Integrable (deriv H)) (a b : ℝ) :
    variation H b - variation H a = ∫ t in a..b, ‖deriv H t‖ := by
  rw [sub_eq_iff_eq_add', variation, variation]
  exact (intervalIntegral.integral_add_adjacent_intervals hi.norm.intervalIntegrable
    hi.norm.intervalIntegrable).symm

lemma variation_mono (hi : Integrable (deriv H)) : Monotone (variation H) := by
  intro a b hab
  rw [← sub_nonneg, variation_diff hi]
  exact intervalIntegral.integral_nonneg_of_forall hab fun _ => norm_nonneg _

lemma Arch.change_bound (ha : Arch H C) (hi : Integrable (deriv H)) {a b : ℝ} (hab : a ≤ b) :
    ‖H b - H a‖ ≤ variation H b - variation H a := by
  rw [variation_diff hi, ← ha.ftc hi]
  exact intervalIntegral.norm_integral_le_integral_norm hab

lemma Arch.value_bound (ha : Arch H C) (hi : Integrable (deriv H)) {t : ℝ} (ht : 0 ≤ t) :
    ‖H t‖ ≤ variation H t := by
  simpa [ha.zero, variation] using ha.change_bound hi ht

def balance (H : ℝ → ℂ) (t : ℝ) := √t * variation H t + variation H t⁻¹

def flux (H : ℝ → ℂ) (t : ℝ) :=
  (1/(2*√t)) * variation H t + √t * ‖deriv H t‖ + -(t^2)⁻¹ * ‖deriv H t⁻¹‖

lemma balance_limit (hi : Integrable (deriv H)) :
    Tendsto (balance H) (𝓝[>] 0) (𝓝 (outside H 0)) := by
  have hv : Tendsto (fun t : ℝ => variation H t⁻¹) (𝓝[>] 0) (𝓝 (outside H 0)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hi.norm.integrableOn tendsto_inv_nhdsGT_zero
  have hd : Tendsto (fun t : ℝ => √t * variation H t) (𝓝[>] 0) (𝓝 0) := by
    have hr : Tendsto (fun t : ℝ => √t * variation H 1) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_sqrt.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).mul_const (variation H 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht using
        mul_nonneg (sqrt_nonneg _) (variation_nonneg _ (le_of_lt ht))
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with t ht
      exact mul_le_mul_of_nonneg_left (variation_mono hi (le_of_lt ht)) (sqrt_nonneg _)
  unfold balance
  simpa only [zero_add] using hd.add hv

lemma balance_deriv (ha : Arch H C) (hi : Integrable (deriv H)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (balance H) (flux H t) t := by
  have h := (variation_deriv ha hi (inv_pos.mpr ht)).comp t (hasDerivAt_inv ht.ne')
  rw [mul_comm ‖deriv H t⁻¹‖] at h
  exact ((hasDerivAt_sqrt ht.ne').mul (variation_deriv ha hi ht)).add h

lemma flux_bound (ha : Arch H C) (hd : dual H) (hi : Integrable (deriv H))
    {a t : ℝ} (ha₀ : 0 ≤ a) (hat : a < t) (ht : t ≤ 1) :
    (variation H a - ‖H a‖)/2 ≤ flux H t := by
  have hp := ha₀.trans_lt hat
  have hl : variation H a - ‖H a‖ ≤ variation H t - ‖H t‖ := by
    linarith [(norm_sub_norm_le (H t) (H a)).trans (ha.change_bound hi hat.le)]
  have hh : (1:ℝ)/2 ≤ 1/(2*√t) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [sqrt_le_one.mpr ht])
  have hh' := mul_le_mul hh hl (sub_nonneg.mpr (ha.value_bound hi ha₀)) (by positivity)
  have hk := ha.inverse hd hp
  rw [one_div (t^2), one_div t] at hk
  unfold flux
  linarith

lemma balance_step (ha : Arch H C) (hd : dual H) (hi : Integrable (deriv H))
    {a b : ℝ} (hpos : 0 < a) (hab : a < b) (hb : b ≤ 1) :
    (b-a) * ((variation H a - ‖H a‖)/2) ≤ balance H b - balance H a := by
  obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope (balance H) (flux H) hab
    (fun x hx => (balance_deriv ha hi (hpos.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => balance_deriv ha hi (hpos.trans hx.1))
  rw [mul_comm, ← le_div_iff₀ (by linarith : 0 < b-a), ← h]
  exact flux_bound ha hd hi hpos.le ht.1 (ht.2.le.trans hb)

theorem outside_le (ha : Arch H C) (hd : dual H) (hi : Integrable (deriv H))
    {b : ℝ} (hp : 0 < b) (hb : b ≤ 1) :
    outside H b⁻¹ ≤ √b * variation H b := by
  have hh : outside H 0 ≤ balance H b := by
    apply le_of_tendsto (balance_limit hi)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp)] with a ha' hab
    exact sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr (le_of_lt hab))
      (div_nonneg (sub_nonneg.mpr (ha.value_bound hi (le_of_lt ha'))) (by norm_num))).trans
      (balance_step ha hd hi ha' hab hb))
  unfold balance at hh
  linarith [outside_add hi (inv_pos.mpr hp).le]

end GridStability
