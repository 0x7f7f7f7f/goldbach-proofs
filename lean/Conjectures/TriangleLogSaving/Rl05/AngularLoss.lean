import Conjectures.TriangleLogSaving.Rl05.AngularApprox

noncomputable section
namespace Twist.RL
open Osc Finset Real MeasureTheory
variable {D : Device} {b : Base} {K : ℕ} {P : Arc D} {m : ℝ → ℝ} {t r : ℝ}

def coeff (D : Device) (b : Base) (r : ℝ) :=
  if D.A.sum 1 r = 0 then 2 * unitLoss (b.w 8) / √(scale D b r) else 0
def Arc.loss (P : Arc D) (b : Base) (m : ℝ → ℝ) :=
  ∑ r ∈ P.zeros, coeff D b r * quartic (m r)

lemma coeff_nn (D : Device) (b : Base) (r : ℝ) : 0 ≤ coeff D b r := by
  unfold coeff
  split
  · exact div_nonneg (mul_nonneg zero_le_two ((by norm_num : (0:ℝ) ≤ 1/1000).trans
      (loss_ge (b.ge (by decide))))) (sqrt_nonneg _)
  exact le_rfl

lemma sqrt_scale (hp : P.Calibrated b) (hr : r ∈ P.zeros) :
    b.w 599999 ≤ √(scale D b r) ∧ √(scale D b r) ≤ b.w 600001 := by
  have hc : b.w (-2) ≤ ‖D.A.vec r‖ := (b.le (by decide)).trans
    ((hp.coeff _ hr).1.trans (half_le_self (norm_nonneg _)))
  have hh := mul_le_mul_of_nonneg_left hc (b.nn 1200000)
  rw [b.prod] at hh
  have hu : scale D b r ≤ b.w (600001*2) :=
    b.mul_le le_rfl (hp.coeff _ hr).2 (norm_nonneg _) (by decide)
  exact ⟨(b.sqrt 599999).ge.trans (sqrt_le_sqrt hh), (sqrt_le_sqrt hu).trans_eq (b.sqrt _)⟩

lemma coeff_origin (hb : Rich b) (hp : P.Calibrated b) : b.w (-600002) ≤ coeff D b 0 := by
  rw [coeff,if_pos D.A.stationary]
  obtain ⟨hl,hu⟩ := sqrt_scale hp P.origin
  rw [le_div_iff₀ ((b.p _).trans_le hl)]
  refine (b.mul_le le_rfl hu (sqrt_nonneg _) (k := -1) (by decide)).trans ?_
  have he := one_div_le_one_div_of_le (by norm_num) (hb.num (show (1000:ℝ) ≤ 10^80 by norm_num))
  rw [one_div (b.w _),b.inv] at he
  linarith [loss_ge (b.ge (show (0:ℤ) ≤ 8 by decide))]

lemma cost_half (hp : P.Calibrated b) (hm : Regular b m) (hr : r ∈ P.zeros)
    (ht : b.w (-1) ≤ t) :
    |(∫ u in (0:ℝ)..t, shape (m r) (scale D b r * u^2) - 4/45) +
      (quartic (m r) / √(scale D b r)) * unitLoss (b.w 8)| ≤ b.w (-600021) := by
  have hs := (sqrt_scale hp hr).1
  generalize scale D b r = c at hs ⊢
  have hc : 0 < c := Real.sqrt_pos.mp ((b.p _).trans_le hs)
  have hn := hm.pos r
  have hi : 0 < quartic (m r) / √c := by
    exact div_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn)) ((b.p _).trans_le hs)
  have hq : quartic (m r) ≤ b.w 1 :=
    (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt ((hm.hi r).trans
      (b.le (show (2:ℤ) ≤ 1*2*2 by decide))))).trans_eq
        (by rw [b.sqrt,b.sqrt])
  have ha : quartic (m r) / √c ≤ b.w (-599998) :=
    (div_le_div₀ (b.nn _) hq (b.p _) hs).trans_eq (b.div 1 599999)
  have hy : b.w 8 ≤ t / (quartic (m r) / √c) := by
    rw [le_div_iff₀ hi]
    exact (b.mul_le le_rfl ha hi.le (by decide)).trans ht
  have hz := scaled_error hn hc (b.p 8) hy
  refine hz.trans ?_
  rw [b.pow,one_div,b.inv]
  exact b.mul_le ha (b.add (k := -23) (by decide) (by decide))
    (add_nonneg (b.nn _) (b.nn _)) (by decide)

lemma proxy_est (hp : P.Calibrated b) (hm : Regular b m) (hr : r ∈ P.zeros) :
    |(∫ t in P.a..P.a+2*π, proxy D b m r t) + coeff D b r * quartic (m r)| ≤
      b.w (-600020) := by
  by_cases hd : D.A.sum 1 r = 0
  · let f := fun u : ℝ => shape (m r) (scale D b r * u^2) - 4/45
    have hl : (∫ t in P.a..r, proxy D b m r t) = ∫ t in (0:ℝ)..r-P.a, f t := by
      rw [← sub_self r,← intervalIntegral.integral_comp_sub_left f r]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only [f]
      rw [proxy,if_pos hd,← neg_sub r t,neg_sq]
    have hu : (∫ t in r..P.a+2*π, proxy D b m r t) = ∫ t in (0:ℝ)..P.a+2*π-r, f t := by
      rw [← sub_self r,← intervalIntegral.integral_comp_sub_right f r]
      apply intervalIntegral.integral_congr
      intro t _
      rw [proxy,if_pos hd]
    have hi := proxy_ct hm D r
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable P.a r)
      (hi.intervalIntegrable r (P.a+2*π)),hl,hu,coeff,if_pos hd]
    have he := hp.margin r hr
    have hv := b.add_le (cost_half hp hm hr he.1) (cost_half hp hm hr he.2)
      (k := -600020) (by decide) (by decide)
    refine le_trans ?_ ((abs_add_le _ _).trans hv)
    apply le_of_eq
    congr 1
    dsimp only [f]
    ring
  simp only [proxy,coeff,hd,ite_false,zero_mul,intervalIntegral.integral_zero,add_zero,abs_zero]
  exact b.nn _

end Twist.RL
end
