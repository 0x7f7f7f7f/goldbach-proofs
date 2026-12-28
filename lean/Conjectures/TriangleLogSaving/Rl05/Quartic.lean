import Conjectures.TriangleLogSaving.Rl05.QuarticHolder

noncomputable section
namespace Twist.RL
open Osc Many Finset MeasureTheory
open scoped Classical

variable {K n : ℕ} {g h : Many.Grid K} {u : ℕ → ℂ} {b : Base}

/-- Keep the dependence on the first right-hand block in the comparison of
    residue classes. The coarser bound in Coupled.compare loses the gain. -/
private lemma close_compare (hc : Coupled g h n) (hr : Many.Ready h b) (hu : Priced u) :
    baseSum g u ≤ 3/2*baseSum h u + 1/10^20 := by
  have hstep := Many.step_real h.Q
  have hlow : (10:ℝ)^80 ≤ (↑(6*n+1:ℕ):ℝ) := by
    rw [← hc.stop]
    have hl : b.w 1 ≤ Real.log K := (b.le (by decide)).trans_eq hr.log.symm
    exact hr.cash.trans (hl.trans ((le_mul_of_one_le_left
      (show 0 ≤ Real.log K by linarith [h.full]) hstep).trans
        (h.room.trans (Nat.cast_le.mpr h.size))))
  rw [baseSum,baseSum,collect (Or.inl hc.two) hc.start _ (score_off K u),
    collect (Or.inr hc.three) hc.stop _ (score_off K u),hc.two,hc.three]
  simp only [group,ite_true,show ¬(3:ℕ)=2 by decide,ite_false]
  let F := fun i => roof K u (6*i+1)
  have hh : n ≤ K := by have := hc.high;omega
  have ht := sum_Ico_sub F hh
  have hs : ∑ i ∈ Ico n K, (F i-F (i+1)) ≤ 1/10^20 := by
    simp_rw [show ∀ i, F i-F (i+1) = -(F (i+1)-F i) from fun i => (neg_sub ..).symm]
    rw [sum_neg_distrib,ht,neg_sub]
    refine (sub_le_self _ (roof_nn ..)).trans ?_
    unfold F;rw [roof,div_le_iff₀ (by positivity)]
    linarith only [shield_cap K (6*n+1) hu,hlow]
  refine le_trans ?_ (add_le_add le_rfl hs)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have he := within K hu i
  norm_num [sum_insert,F]
  linarith

private lemma scale_loss (hr : Many.Ready h b) (hu : Priced u) :
    quartic (3*baseSum h u)^3 * b.w (-5) ≤ 1/10^20 := by
  have hb : 1 ≤ b.w 1 := b.ge (by decide)
  have hq : quartic (3*baseSum h u) ≤ b.w 1 := by
    have ht : 3*baseSum h u ≤ b.w 1 ^ 2 := by
      have hh : 48 * b.w 1 ≤ b.w 1 ^ 2 := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right ((by norm_num : (48:ℝ) ≤ 10^80).trans hr.cash) (b.nn _)
      linarith only [base_control hr hu,hh]
    exact Real.sqrt_le_iff.mpr ⟨b.nn _,(Real.sqrt_le_iff.mpr ⟨b.nn _,ht⟩).trans
      (le_self_pow₀ hb (by decide : (2:ℕ) ≠ 0))⟩
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hq 3)
    (b.nn (-5)))
  rw [b.pow,b.prod]
  apply le_trans (b.le (by decide : (1:ℤ)*↑(3:ℕ) + -5 ≤ -1))
  rw [← b.inv, one_div]
  exact (inv_le_inv₀ (b.p _) (by norm_num)).mpr ((by norm_num : (10:ℝ)^20 ≤ 10^80).trans hr.cash)

lemma quartic_gain (hc : Coupled g h n) (hr : Many.Ready h b)
    (hu : Priced u) (he : u 0 = 1) (s : ℝ) :
    b.w (-5) + quartic (2*g.factor*baseSum g u) ≤
      ∫ t, quartic (2*h.factor*sampled h u s t) ∂unitLaw := by
  have hk : 48 ≤ K := by have := hc.low; have := hc.high; omega
  have hp := (prize_lower hc.three (by rw [hc.stop]; exact hc.high) hk).trans
    (prize_to_base h u he)
  have h₁ : 0 < 3*baseSum h u := by linarith
  have h₂ : 0 ≤ 2*baseSum g u := by
    unfold baseSum score
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => by positivity)
  have hq : 0 < quartic (3*baseSum h u) := by unfold quartic; positivity
  have hy := cubic_young (quartic (3*baseSum h u)) (quartic (2*baseSum g u))
  rw [quartic_four h₁.le, quartic_four h₂] at hy
  rw [factor2 hc.two, factor3 hc.three, mul_one, show (2:ℝ)*(3/2)=3 by norm_num]
  apply (mul_le_mul_iff_right₀ (pow_pos hq 3)).mp
  rw [mul_add]
  linarith only [hy, mean_lower hc he s, close_compare hc hr hu, scale_loss hr hu]

end Twist.RL
end
