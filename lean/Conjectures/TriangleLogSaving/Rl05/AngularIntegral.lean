import Conjectures.TriangleLogSaving.Rl05.AngularLoss

noncomputable section
namespace Twist.RL.Arc
open Osc Finset Real MeasureTheory
variable {D : Device} {b : Base} {K : ℕ} {P : Arc D} {m : ℝ → ℝ}

lemma sum_bound (hp : P.Calibrated b) (f : ℝ → ℝ) (i : ℤ)
    (hi : ∀ r ∈ P.zeros, f r ≤ b.w i) {k : ℤ} (he : 1+i ≤ k) : ∑ r ∈ P.zeros, f r ≤ b.w k := by
  refine (sum_le_card_nsmul _ _ _ hi).trans ?_
  rw [nsmul_eq_mul]
  exact b.mul_le hp.count le_rfl (b.nn _) he

lemma model_cost (hp : P.Calibrated b) (hm : Regular b m) :
    |(∫ t in P.a..P.a+2*π, ∑ r ∈ P.zeros, proxy D b m r t) + P.loss b m| ≤
      b.w (-600019) := by
  rw [intervalIntegral.integral_finsetSum
    (fun r _ => (proxy_ct hm D r).intervalIntegrable ..),loss,← sum_add_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  exact sum_bound hp (fun r =>
    |(∫ t in P.a..P.a+2*π, proxy D b m r t) + coeff D b r * quartic (m r)|)
    (-600020) (fun r hr => proxy_est hp hm hr) (by decide)

lemma integrated_difference (h : Sized D b K) (hp : P.Calibrated b) (hm : Regular b m) :
    |(∫ t in P.a..P.a+2*π, actual D b K m t) -
      (∫ t in P.a..P.a+2*π, ∑ r ∈ P.zeros, proxy D b m r t)| ≤
      b.w (-600010) + 2 * b.w (-600010) := by
  have hpct : Continuous fun t => ∑ r ∈ P.zeros, proxy D b m r t :=
    continuous_finsetSum _ (fun r _ => proxy_ct hm D r)
  have hwct : Continuous fun t => ∑ r ∈ P.zeros, penalty b r t :=
    continuous_finsetSum _ (fun r _ => penalty_ct b r)
  have hct := (actual_ct hm D K).sub hpct
  rw [← intervalIntegral.integral_sub ((actual_ct hm D K).intervalIntegrable ..)
    (hpct.intervalIntegrable ..)]
  refine (intervalIntegral.abs_integral_le_integral_abs P.ordered).trans
    ((intervalIntegral.integral_mono_on P.ordered (hct.abs.intervalIntegrable ..)
    ((continuous_const.add (hwct.const_mul 2)).intervalIntegrable ..)
      (fun _ ht => difference h hp hm ht)).trans ?_)
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((hwct.const_mul 2).intervalIntegrable ..), intervalIntegral.integral_const,
    smul_eq_mul,add_sub_cancel_left,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun r _ => (penalty_ct b r).intervalIntegrable ..)]
  have he : 2*π ≤ b.w 1 := (show 2*π ≤ 8 by linarith [pi_lt_four]).trans (h.num (by norm_num))
  exact add_le_add (b.mul_le he le_rfl (b.nn _) (by decide))
    (mul_le_mul_of_nonneg_left (sum_bound hp _ (-600011)
      (fun r _ => penalty_est h.toRich r _ _) (by decide)) zero_le_two)

lemma estimate (h : Sized D b K) (hp : P.Calibrated b) (hm : Regular b m) :
    |(∫ t in P.a..P.a+2*π, actual D b K m t) + P.loss b m| ≤ b.w (-600009) := by
  have hd := integrated_difference h hp hm
  have hc := model_cost hp hm
  have hu := b.mul_le (h.num (show (4:ℝ) ≤ 10^80 by norm_num)) (le_refl (b.w (-600010)))
    (b.nn _) (k := -600009) (by decide)
  have he := b.le (show (-600019:ℤ) ≤ -600010 by decide)
  rw [abs_le] at hd hc ⊢
  constructor <;> linarith

end Twist.RL.Arc
end
