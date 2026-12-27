import Conjectures.TriangleLogSaving.Ze02.Variation.Slack
import Conjectures.TriangleLogSaving.Ze02.Fold.Result

/- The copies based at 0 and −2 have endpoint values with a fixed
   relative phase. All remaining copies cost at most the tail from 2. -/
noncomputable section
open MeasureTheory Set Real
namespace GridStability

variable {H : ℝ → ℂ} {C : ℝ}

def errorMass (H : ℝ → ℂ) := ∫ x in Icc (0:ℝ) 1, ‖wrap (deriv H) x‖

lemma balance_error (ha : Arch H C) (hi : Integrable (deriv H)) :
    balance H 1 - outside H 0 ≤ errorMass H := by
  have h := (folding hi ha.reflect_deriv).1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one] at h
  change variation H 1 ≤ errorMass H + outside H 1 at h
  rw [balance, inv_one, Real.sqrt_one, one_mul]
  linarith [outside_add hi zero_le_one]

lemma two_copies (ha : Arch H C) (hd : dual H) (hi : Integrable (deriv H)) :
    ‖(1+phase) * H 1 - H (-2)‖ ≤ errorMass H + outside H 2 := by
  have h := (folding hi ha.reflect_deriv).2
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add hi.intervalIntegrable (hi.comp_sub_right 2).intervalIntegrable,
    intervalIntegral.integral_comp_sub_right, ha.ftc hi, ha.ftc hi, ha.zero,
    show (1:ℝ)-2 = -1 by norm_num, zero_sub] at h
  have he : H (-1) = phase * H 1 := by simpa using hd 1 one_pos
  rw [he, show H 1 - 0 + (phase * H 1 - H (-2)) = (1+phase)*H 1 - H (-2) by ring] at h
  exact h

private lemma small_half (H : ℝ → ℂ) :
    √(1/2:ℝ) * variation H (1/2) ≤ (5/7) * variation H (1/2) := by
  apply mul_le_mul_of_nonneg_right _ (variation_nonneg _ (by norm_num))
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]

theorem endpoint_bound (ha : Arch H C) (hd : dual H) (hi : Integrable (deriv H)) :
    3/2 * ‖H 1‖ ≤ errorMass H + 10/7 * variation H 1 := by
  have hpos : (0:ℝ) < 1/2 := by norm_num
  have hhalf : (1:ℝ)/2 ≤ 1 := by norm_num
  have he := hd _ hpos
  norm_num only [show -(1:ℝ)/(1/2) = -2 by norm_num] at he
  have hn : ‖H (-2)‖ ≤ 5/7 * variation H (1/2) := by
    rw [he, norm_mul, norm_mul, phase_norm, one_mul, Complex.norm_of_nonneg (sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (ha.value_bound hi hpos.le)
      (sqrt_nonneg _)).trans (small_half H)
  have ho := (outside_le ha hd hi hpos hhalf).trans (small_half H)
  rw [show ((1:ℝ)/2)⁻¹ = 2 by norm_num] at ho
  have h := (norm_sub_norm_le ((1 + phase)*H 1) (H (-2))).trans (two_copies ha hd hi)
  rw [norm_mul] at h
  linarith only [h, hn, ho, variation_mono hi hhalf,
    mul_le_mul_of_nonneg_right phase_gap (norm_nonneg (H 1))]

lemma variation_end (ha : Arch H C) (hc : 0 < C) (hi : Integrable (deriv H))
    {a : ℝ} (ha' : 1/2 ≤ a) (ha₁ : a ≤ 1) :
    variation H 1 - variation H a ≤ (1-a)*(2*C) := by
  rw [variation_diff hi]
  have hb (t : ℝ) (ht : t ∈ Icc a 1) : ‖deriv H t‖ ≤ 2*C := by
    have hp : 0 < t := by linarith [ht.1]
    have he := ha.first _ hp.ne'
    rw [abs_of_pos hp] at he
    have hpow : t ^ (-(3:ℝ)/4) ≤ t ^ (-(1:ℝ)) :=
      rpow_le_rpow_of_exponent_ge hp ht.2 (by norm_num)
    rw [rpow_neg_one] at hpow
    have htwo : t⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hp]; linarith [ht.1]
    exact he.trans ((mul_le_mul_of_nonneg_left (hpow.trans htwo) hc.le).trans_eq (mul_comm _ _))
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using
    intervalIntegral.integral_mono_on ha₁ hi.norm.intervalIntegrable intervalIntegrable_const hb

lemma near_equality (ha : Arch H C) (hd : dual H) (hc : 0 < C) (hi : Integrable (deriv H))
    {s K : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (he : errorMass H ≤ K*s^2) :
    variation H 1 - ‖H 1‖ ≤ (4*K + 2*C)*s := by
  let a := 1 - s/2
  have hp : 0 < a := by unfold a; linarith
  have hl : 1/2 ≤ a := by unfold a; linarith
  have hu : a < 1 := by unfold a; linarith
  have step := balance_step ha hd hi hp hu le_rfl
  have low := outside_le ha hd hi hp hu.le
  have hlow : outside H 0 ≤ balance H a := by
    unfold balance
    linarith [outside_add hi (inv_pos.mpr hp).le]
  have hsmall : variation H a - ‖H a‖ ≤ 4*K*s := by
    apply le_of_mul_le_mul_left _ hs
    rw [show 1-a = s/2 by unfold a; ring] at step
    linarith only [step, hlow, (balance_error ha hi).trans he]
  have hh := variation_end ha hc hi hl hu.le
  rw [show 1-a = s/2 by unfold a; ring] at hh
  have hdiff := (norm_sub_norm_le (H a) (H 1))
  rw [norm_sub_rev] at hdiff
  linarith [hdiff.trans (ha.change_bound hi hu.le)]

/-- A quantitative inverse estimate for a self-reciprocal chirp trace. -/
theorem inverse_estimate (ha : Arch H C) (hd : dual H) (hc : 0 < C)
    {s K : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (hk : 0 < K)
    (he : errorMass H ≤ K*s^2) : (∫ x : ℝ, ‖deriv H x‖) ≤ 500*(K+C)*s := by
  have hi := ha.integrable hd
  have h := near_equality ha hd hc hi hs hs₁ he
  have hout := outside_le ha hd hi zero_lt_one le_rfl
  rw [inv_one, sqrt_one, one_mul] at hout
  have hs' : K*s^2 ≤ K*s := mul_le_mul_of_nonneg_left (by nlinarith) hk.le
  rw [total_norm ha]
  linarith only [h, hout, outside_add hi zero_le_one, endpoint_bound ha hd hi,
    he.trans hs', mul_pos hc hs, mul_pos hk hs]

end GridStability
