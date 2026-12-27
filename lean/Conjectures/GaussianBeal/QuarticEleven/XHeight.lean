import Conjectures.GaussianBeal.QuarticEleven.XProof

-- Adapted to exponent eleven from rtchou67, GaussianBeal.QuarticSevenHigh.XHeight.

noncomputable section
namespace G3411X
open Real SeventeenThreeHighMaster GaussCross
variable {A U V e : ℝ}

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma Data.gap (h : Data A U V e) (k : ℝ) (hk : 1 < k)
    (hd : log V + 4 * log k ≤ log U) (b : ℝ) (hb : 0 ≤ b) (hb' : 1+1/k ≤ (1+b/2)^2) :
    rA * (log U - 2/(k^2-1)) - e*log 2 - 9/110*log 3 ≤
      log 2/2 + (b + log U/4)/6 + log 3/4 - 0.3028927 := by
  have hu := h.hu
  have hv := h.hv
  have hp : 0 < k := by linarith
  have hq : 0 < k^2 - 1 := by nlinarith
  have hs : k * Real.sqrt (Real.sqrt V) ≤ Real.sqrt (Real.sqrt U) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul hp.ne' (by positivity),
        log_sqrt (by positivity),log_sqrt (by positivity),log_sqrt (by positivity),log_sqrt (by positivity)]
    linarith only [hd]
  have hs2 := pow_le_pow_left₀ (by positivity) hs 2
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)] at hs2
  have ratio : (1-1/k^2) * Real.sqrt U ≤ Real.sqrt A := by
    have t := (le_abs_self _).trans h.tri
    have he : Real.sqrt V ≤ Real.sqrt U / k^2 :=
      (le_div_iff₀' (by positivity)).mpr hs2
    rw [sub_mul,one_mul,one_div,inv_mul_eq_div]
    linarith only [he,t]
  have pos : 0 < (1-1/k^2) := by
    rw [sub_pos,div_lt_iff₀ (by positivity)]
    linarith
  have log_ratio := log_le_log (by positivity) ratio
  rw [log_mul pos.ne' (by positivity),log_sqrt hu.le,log_sqrt h.ha.le] at log_ratio
  have lx := Real.log_le_sub_one_of_pos (inv_pos.mpr pos)
  rw [log_inv,show (1-1/k^2)⁻¹-1=1/(k^2-1) by field_simp;ring] at lx
  have sy : Real.sqrt (Real.sqrt V) + Real.sqrt (Real.sqrt U) ≤
      (1+1/k) * Real.sqrt (Real.sqrt U) := by
    have he := (le_div_iff₀' hp).mpr hs
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    linarith only [he]
  have ls := log_le_log (by positivity) sy
  rw [log_mul (by positivity) (by positivity),log_sqrt (by positivity),log_sqrt hu.le] at ls
  have ly : log (1+1/k) ≤ b := by
    have l := log_le_log (by positivity) hb'
    rw [log_pow,Nat.cast_ofNat] at l
    linarith only [l,Real.log_le_sub_one_of_pos (show 0 < 1+b/2 by positivity)]
  have hx := h.log_bound
  unfold rA at hx ⊢
  rw [show (2:ℝ)/(k^2-1)=2*(1/(k^2-1)) by ring]
  linarith only [log_ratio,lx,ls,ly,hx]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem cap {a b c : GaussianInt}
    (ha : 2 ≤ gN a) (hb : 2 ≤ gN b) (hc : 2 ≤ gN c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (hv : 110 * log 2 < log (↑(gN c ^ 11 : ℕ)))
    (heqn : a ^ 3 + b ^ 4 = c ^ 11)
    (gap : log (↑(gN c ^ 11 : ℕ)) + (if 2 ∣ gN c then 13 else 17.3) * log 2 <
      log (↑(gN b ^ 4 : ℕ))) :
    False := by
  have h := observed a b c ha hb hc hab hac hbc heqn
  have hl : 0 ≤ log 2 := by linarith [log_two_gt_d9]
  by_cases hc2 : 2 ∣ gN c
  · rw [ite_eq_left hc2] at gap
    have hi := log_le_log (show 0 < (9:ℝ)^4 by norm_num)
      (show (9:ℝ)^4 ≤ 2^13 by norm_num)
    rw [log_pow,log_pow] at hi
    push_cast at hi
    have hx := h.gap 9 (by norm_num) (by linarith only [hi,gap])
      0.109 (by norm_num) (by norm_num)
    have he : cost b c ≤ 0.2316 := by unfold cost; rw [ite_eq_left hc2]; split <;> norm_num
    have hy := mul_le_mul_of_nonneg_right he hl
    norm_num [rA] at hx gap hv
    linarith only [hx,hy,hv,gap,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  · rw [ite_eq_right hc2] at gap
    have hi := log_le_log (show 0 < (20:ℝ)^40 by norm_num)
      (show (20:ℝ)^40 ≤ 2^173 by norm_num)
    rw [log_pow,log_pow] at hi
    push_cast at hi
    have hx := h.gap 20 (by norm_num) (by linarith only [hi,gap])
      0.0494 (by norm_num) (by norm_num)
    have he : cost b c ≤ 0.296 := by unfold cost; split_ifs <;> norm_num
    have hy := mul_le_mul_of_nonneg_right he hl
    norm_num [rA] at hx gap hv
    linarith only [hx,hy,hv,gap,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

end G3411X
end
