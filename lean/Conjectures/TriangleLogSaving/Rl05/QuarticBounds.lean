import Conjectures.TriangleLogSaving.Rl05.Core

noncomputable section
namespace Twist.RL
open Osc Many Finset MeasureTheory
open scoped Classical
variable {K n : ℕ} {g h : Many.Grid K} {u : ℕ → ℂ} {b : Base}

lemma base_control (hr : Many.Ready h b) (hu : Priced u) :
    baseSum h u ≤ 16*b.w 1 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.right_cost.trans hr.debt)
    (by norm_num : (0:ℝ) ≤ 16))
  rw [baseSum,mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [score,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _)
    ((prefix_bound K u r).trans (shield_cap _ _ hu)) 2).trans (by norm_num)) (by positivity)

lemma prize_to_base (h : Many.Grid K) (u : ℕ → ℂ) (he : u 0 = 1) :
    ∑ r ∈ h.right, prize K r ≤ baseSum h u := by
  refine sum_le_sum fun r hr => ?_
  rw [prize,score]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [bonus];split
  next hx => rw [prefix_lone hx (Many.axes_mem.mp (h.right_sub hr)).2.1 he];norm_num
  exact sq_nonneg _

lemma visit_upper (hu : Priced u) (K r : ℕ) (s t : ℝ) : ‖visit K u r s t‖ ≤ 128 := by
  let z := orb s*turn t
  have hz : ‖z‖ ≤ 3/4 := orb_cap .. 
  have hh : ‖prefix3 K u r z‖ ≤ 16 := by
    have hs := hasSum_geometric_of_lt_one (norm_nonneg z) (show ‖z‖ < 1 by linarith)
    refine le_trans (b := 4 * ∑ i ∈ range (K+1), ‖z‖^i) ?_ ?_
    · rw [prefix3,mul_sum]
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun i _ => ?_
      rw [norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_right ((prefix_bound K u _).trans (shield_cap _ _ hu)) (by positivity)
    apply le_trans (mul_le_mul_of_nonneg_left (hs.summable.sum_le_tsum _
      fun i _ => pow_nonneg (norm_nonneg z) i) (by norm_num : (0:ℝ) ≤ 4))
    rw [hs.tsum_eq]
    have hi : (1 - ‖z‖)⁻¹ ≤ 4 := (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
    linarith
  have hv := geo_floor K hz
  change ‖prefix3 K u r z / polyG K z‖ ≤ _
  rw [norm_div,div_le_iff₀ (by linarith)]
  linarith

lemma sampled_control (hr : Many.Ready h b) (hu : Priced u) (s t : ℝ) :
    sampled h u s t ≤ 16384*b.w 1 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.right_cost.trans hr.debt)
    (by norm_num : (0:ℝ) ≤ 16384))
  rw [sampled,mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _)
    (visit_upper hu K r s t) 2).trans (by norm_num)) (by positivity)

lemma prize_to_sampled (h : Many.Grid K) (u : ℕ → ℂ) (he : u 0 = 1) (s t : ℝ) :
    ∑ r ∈ h.right, prize K r ≤ sampled h u s t := by
  refine sum_le_sum fun r hr => ?_
  rw [prize]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [bonus];split
  next hx =>
    rw [visit,quotient,prefix_full hx (Many.axes_mem.mp (h.right_sub hr)).2.1 he,
      norm_div,norm_one]
    have hp := geo_floor K (orb_cap s t)
    have hl : 1/4 ≤ 1/‖polyG K (orb s*turn t)‖ :=
      one_div_le_one_div_of_le (by linarith) (geo_cap K (orb_cap s t))
    exact le_trans (by norm_num : (1:ℝ)/4096 ≤ (1/4)^2)
      (pow_le_pow_left₀ (by norm_num) hl 2)
  exact sq_nonneg _

lemma num_bounds (hc : Coupled g h n) (hl : Many.Ready g b) (hr : Many.Ready h b)
    (hu : Priced u) (he : u 0 = 1) (s t : ℝ) :
    (b.w (-1) ≤ numTwo g u ∧ numTwo g u ≤ b.w 2) ∧
    (b.w (-1) ≤ numThree h u s t ∧ numThree h u s t ≤ b.w 2) := by
  have hk : 48 ≤ K := by have := hc.high;have := hc.low;omega
  have hp := prize_lower hc.three (by rw [hc.stop];exact hc.high) hk
  have hsub : h.right ⊆ g.right := by
    intro r hr'
    obtain ⟨ha,hb,hd⟩ := (right_mem hc.stop).mp hr'
    rw [hc.three,free3] at hd
    exact (right_mem hc.start).mpr ⟨ha,hb,by rw [hc.two,free2];exact hd.1⟩
  have hg := hp.trans ((prize_to_base h u he).trans
    (sum_le_sum_of_subset_of_nonneg (f := score K u) hsub (fun r _ _ => by unfold score;positivity)))
  change 1/200000 ≤ baseSum g u at hg
  have hh := hp.trans (prize_to_sampled h u he s t)
  have hx : b.w (-1) ≤ 1/200000 := by
    rw [← b.inv, one_div]
    exact (inv_le_inv₀ (b.p _) (by norm_num)).mpr ((by norm_num : (200000:ℝ) ≤ 10^80).trans hr.cash)
  have ht : 50000 * b.w 1 ≤ b.w 2 := by
    exact (mul_le_mul_of_nonneg_right
      ((by norm_num : (50000:ℝ) ≤ 10^80).trans hr.cash) (b.nn _)).trans_eq (b.prod 1 1)
  rw [numTwo,numThree,factor2 hc.two,factor3 hc.three]
  have hb := base_control hl hu
  have hm := sampled_control hr hu s t
  exact ⟨⟨by linarith, by linarith [b.p 1]⟩, ⟨by linarith, by linarith [b.p 1]⟩⟩

end Twist.RL
end
