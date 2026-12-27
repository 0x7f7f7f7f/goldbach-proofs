import Conjectures.GaussianBeal.QuarticSevenHigh.XProof

noncomputable section
namespace G347X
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
private lemma Data.high (h : Data A U V e) (he : e ≤ 0.296)
    (gap : log V + 11.3 * log 2 + 0.2*(log V - 104.5 * log 2) < log U) :
    log U < 129 * log 2 := by
  by_contra! hl
  have hi := log_le_log (show 0 < (10.35:ℝ)^8 by norm_num)
    (show (10.35:ℝ)^8 ≤ 2^27 by norm_num)
  rw [log_pow,log_pow] at hi
  push_cast at hi
  have hd : log V + 4 * log 10.35 ≤ log U := by linarith only [hi,gap,hl]
  have hx := h.gap 10.35 (by norm_num) hd 0.0945 (by norm_num) (by norm_num)
  have hy := mul_le_mul_of_nonneg_right he (show (0:ℝ) ≤ log 2 by linarith [log_two_gt_d9])
  norm_num [rA] at hx
  linarith only [hx,hy,hl,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma Data.even (h : Data A U V e) (he : e ≤ 0.189)
    (hv : 104.5 * log 2 ≤ log V)
    (gap : log V + 11.3 * log 2 + 0.2*(log V - 104.5 * log 2) < log U) :
    False := by
  have hi := log_le_log (show 0 < (7.05:ℝ)^40 by norm_num)
    (show (7.05:ℝ)^40 ≤ 2^113 by norm_num)
  rw [log_pow,log_pow] at hi
  push_cast at hi
  have hd : log V + 4 * log 7.05 ≤ log U := by linarith only [hi,gap,hv]
  have hx := h.gap 7.05 (by norm_num) hd 0.1372 (by norm_num) (by norm_num)
  have hy := mul_le_mul_of_nonneg_right he (show (0:ℝ) ≤ log 2 by linarith [log_two_gt_d9])
  norm_num [rA] at hx
  linarith only [hx,hy,hv,gap,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma Data.seven (h : Data A U V e) (he : e ≤ 0.2316)
    (hv : 108.625 * log 2 ≤ log V)
    (gap : log V + 11.3 * log 2 + 0.2*(log V - 104.5 * log 2) < log U) :
    False := by
  have hi := log_le_log (show 0 < (8.16:ℝ)^32 by norm_num)
    (show (8.16:ℝ)^32 ≤ 2^97 by norm_num)
  rw [log_pow,log_pow] at hi
  push_cast at hi
  have hd : log V + 4 * log 8.16 ≤ log U := by linarith only [hi,gap,hv]
  have hx := h.gap 8.16 (by norm_num) hd 0.1191 (by norm_num) (by norm_num)
  have hy := mul_le_mul_of_nonneg_right he (show (0:ℝ) ≤ log 2 by linarith [log_two_gt_d9])
  norm_num [rA] at hx
  linarith only [hx,hy,hv,gap,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma lower {q y : ℕ} (hy : q ≤ y) (k n : ℕ) (h : 2^k ≤ (q^7)^n) :
    (k:ℝ) * log 2 ≤ (n:ℝ) * log ((y^7:ℕ):ℝ) := by
  have hle : (2:ℝ)^k ≤ ((y^7:ℕ):ℝ)^n := by
    exact_mod_cast h.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left hy 7) n)
  rw [← log_pow,← log_pow]
  exact log_le_log (by positivity) hle

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem cap {a b c : GaussianInt}
    (ha : 2 ≤ gN a) (hb : 2 ≤ gN b) (hc : 2 ≤ gN c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (hlarge : 31238 < gN c)
    (heqn : a ^ 3 + b ^ 4 = c ^ 7)
    (gap : log (↑(gN c ^ 7 : ℕ)) + 11.3 * log 2 +
      0.2*(log (↑(gN c ^ 7 : ℕ)) - 104.5 * log 2) < log (↑(gN b ^ 4 : ℕ))) :
    gN b ^ 4 < 2 ^ 129 ∧ gN c ≤ 93000 ∧ ¬ 2 ∣ gN b ∧
      (2 ∣ gN c → gN c ≤ 47000 ∧ ¬ 4 ∣ gN c) := by
  have h := observed a b c ha hb hc hab hac hbc heqn
  have hu := h.high (by unfold cost; split_ifs <;> norm_num) gap
  have hv : 104.5 * log 2 ≤ log (↑(gN c ^ 7 : ℕ)) := by
    have h₁ := lower (show 31239 ≤ gN c by omega) 209 2 (by norm_num)
    norm_num only [Nat.cast_ofNat] at h₁
    linarith only [h₁]
  have hpar : ¬ (2 ∣ gN b ∨ 4 ∣ gN c) := by
    intro hp
    exact h.even (by simp [cost,hp]) hv gap
  refine ⟨?_,?_,(not_or.mp hpar).1,fun hc2 => ⟨?_,(not_or.mp hpar).2⟩⟩
  · have hs : ((gN b ^ 4 : ℕ):ℝ) < 2 ^ 129 := by
      rw [← log_lt_log_iff h.hu (by positivity),log_pow,Nat.cast_ofNat]
      exact hu
    exact_mod_cast hs
  · by_contra! hh
    have h₁ := lower (show 93001 ≤ gN c by omega) 231 2 (by norm_num)
    norm_num only [Nat.cast_ofNat] at h₁
    linarith only [gap,h₁,hu]
  · by_contra! hh
    have h₁ := lower (show 47001 ≤ gN c by omega) 869 8 (by rw [show (869:ℕ) = 217 * 4 + 1 by decide, pow_succ, pow_mul]; norm_num)
    norm_num only [Nat.cast_ofNat] at h₁
    exact h.seven (by simp [cost,hpar,hc2]) (by linarith only [h₁]) gap

end G347X
end
