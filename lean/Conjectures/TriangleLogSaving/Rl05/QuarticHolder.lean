import Conjectures.TriangleLogSaving.Rl05.QuarticStrict

noncomputable section
namespace Twist.RL
open Osc Many Finset MeasureTheory
open scoped Classical
variable {K n : ℕ} {g h : Many.Grid K} {u : ℕ → ℂ} {b : Base}

lemma cubic_young (a b : ℝ) : 4*a^3*b ≤ 3*a^4 + b^4 := by
  have h := mul_nonneg (sq_nonneg (a-b)) (add_nonneg (sq_nonneg (a+b))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg a)))
  linarith only [h]

private def pair (K : ℕ) (u : ℕ → ℂ) (r : ℕ) (s t : ℝ) :=
  (3 / (r:ℝ) * (Real.sqrt ‖prefix2 K u r‖)^3) * Real.sqrt ‖visit K u r s t‖

private lemma rt_four (z : ℂ) : (Real.sqrt ‖z‖)^4 = ‖z‖^2 := by
  rw [show 4=2*2 from rfl, pow_mul,Real.sq_sqrt (norm_nonneg _)]

private lemma pair_upper {r : ℕ} (s t S T : ℝ) :
    4 * (T^3*S) * pair K u r s t ≤
      3*T^4 * (3*score K u r) + S^4 * (3*(‖visit K u r s t‖^2 / (r:ℝ))) := by
  let a := Real.sqrt ‖prefix2 K u r‖
  let z := Real.sqrt ‖visit K u r s t‖
  calc
    _ = 3/(r:ℝ) * (4*(a*T)^3*(z*S)) := by unfold a z pair; ring
    _ ≤ 3/(r:ℝ) * (3*(a*T)^4 + (z*S)^4) :=
      mul_le_mul_of_nonneg_left (cubic_young _ _) (by positivity)
    _ = _ := by
      unfold a z score
      rw [mul_pow, mul_pow, rt_four, rt_four]
      ring

private lemma pair_lower {r : ℕ} (hk : 1 ≤ K) (hr : r ≤ K) (he : u 0 = 1) (s : ℝ) :
    3*score K u r + (3/10^11)*prize K r ≤ ∫ t, pair K u r s t ∂unitLaw := by
  have heq : (Real.sqrt ‖prefix2 K u r‖)^3 * bonus K r = bonus K r := by
    rw [bonus];split
    next hx => rw [prefix_lone hx hr he];simp
    exact mul_zero _
  unfold pair
  rw [integral_const_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (visit_bonus hk hr he s) (by positivity))
  apply le_of_eq
  rw [score, prize, mul_add, ← rt_four (prefix2 K u r)]
  linear_combination -3 / (r:ℝ) / 10^11 * heq

lemma quartic_holder {s t : ℝ} (hp : 0 < baseSum h u) (hq : 0 < sampled h u s t) :
    ∑ r ∈ h.right, pair K u r s t ≤
    quartic (3*baseSum h u)^3 * quartic (3*sampled h u s t) := by
  let S := quartic (3*baseSum h u)
  let T := quartic (3*sampled h u s t)
  have hs : S^4 = 3*baseSum h u := quartic_four (by positivity)
  have ht : T^4 = 3*sampled h u s t := quartic_four (by positivity)
  have hS : 0 < S := by unfold S quartic; positivity
  have hT : 0 < T := by unfold T quartic; positivity
  change _ ≤ S^3 * T
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 4*(T^3*S))).mp
  rw [mul_sum]
  apply (sum_le_sum (fun r (_ : r ∈ h.right) => pair_upper (u := u) (K := K)
    (r := r) s t S T)).trans
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum]
  change 3*T^4*(3*baseSum h u) + S^4*(3*sampled h u s t) ≤ _
  rw [← hs, ← ht]
  exact le_of_eq (by ring)

lemma mean_lower (hc : Coupled g h n) (he : u 0 = 1) (s : ℝ) :
    3*baseSum h u + 1/10^17 ≤
      quartic (3*baseSum h u)^3 * ∫ t, quartic (3*sampled h u s t) ∂unitLaw := by
  have hk : 48 ≤ K := by have := hc.low;have := hc.high;omega
  have hp := prize_lower hc.three (by rw [hc.stop]; exact hc.high) hk
  have h₁ := hp.trans (prize_to_base h u he)
  have h₂ (t : ℝ) := hp.trans (prize_to_sampled h u he s t)
  have hi (r : ℕ) : Integrable (pair K u r s) unitLaw :=
    (unit_int (visit_ct K u r s).norm.sqrt).const_mul _
  have hj : Integrable (fun t => quartic (3*sampled h u s t)) unitLaw :=
    unit_int ((continuous_const.mul (sampled_ct h u s)).sqrt.sqrt)
  rw [← integral_const_mul]
  apply le_trans _ (integral_mono (integrable_finsetSum h.right (fun r _ => hi r))
    (hj.const_mul _) (fun t => quartic_holder (by linarith : 0 < baseSum h u)
      (by linarith [h₂ t] : 0 < sampled h u s t)))
  rw [integral_finsetSum _ (fun r _ => hi r)]
  refine le_trans ?_ (sum_le_sum (fun r hr => pair_lower (by omega : 1 ≤ K)
    (Many.axes_mem.mp (h.right_sub hr)).2.1 he s))
  rw [sum_add_distrib,← mul_sum,← mul_sum,baseSum]
  linarith only [hp]

end Twist.RL
end
