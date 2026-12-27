import Conjectures.GaussianBeal.CubeLargePair.PairX

noncomputable section

namespace GaussCross
open SeventeenThreeHighMaster

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
structure XView (A U V : ℝ) : Prop where
  ha : 0 < A
  hu : 0 < U
  hv : 0 < V
  tri : |Real.sqrt U - Real.sqrt V| ≤ Real.sqrt A
  log_bound :
    rA * log A - 151 / 440 * log 2 - 9 / 110 * log 3 ≤
      log 2 / 2 + log (Real.sqrt (Real.sqrt V) + Real.sqrt (Real.sqrt U)) / 6 +
        log 3 / 4 - 0.3028927

variable {A U V : ℝ}

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma XView.flip (h : XView A U V) : XView A V U := by
  refine ⟨h.ha,h.hv,h.hu,?_,?_⟩
  · rw [abs_sub_comm];exact h.tri
  · rw [add_comm (Real.sqrt (Real.sqrt U))]
    exact h.log_bound

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma observed (a b c : GaussianInt) (m n : ℕ) (hm : 11 ≤ m) (hn : 7 ≤ n) (om : Odd m)
    (ha : 2 ≤ gN a) (hb : 2 ≤ gN b) (hc : 2 ≤ gN c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (heqn : a ^ 3 + b ^ m = c ^ n) :
    XView (gN a^3 : ℕ) (gN b^m : ℕ) (gN c^n : ℕ) := by
  obtain ⟨a', b', c', haN, hbN, hcN, hab', hac', hbc', hreg, heqn'⟩ :=
    PairN.normalize om heqn
  rw [← haN, ← hbN, ← hcN]
  have hab'' := hab' hab
  have hac'' := hac' hac
  have hbc'' := hbc' hbc
  have ha' : 2 ≤ gN a' := haN ▸ ha
  have hb' : 2 ≤ gN b' := hbN ▸ hb
  have hc' : 2 ≤ gN c' := hcN ▸ hc
  have ha0 : a' ≠ 0 := gN_pos_iff.mp (by omega)
  have hb0 : b' ≠ 0 := gN_pos_iff.mp (by omega)
  have hc0 : c' ≠ 0 := gN_pos_iff.mp (by omega)
  rw [← gN_pow,← gN_pow,← gN_pow]
  refine ⟨by exact_mod_cast gN_pos_iff.mpr (pow_ne_zero 3 ha0),
    by exact_mod_cast gN_pos_iff.mpr (pow_ne_zero m hb0),
    by exact_mod_cast gN_pos_iff.mpr (pow_ne_zero n hc0),?_,?_⟩
  · have t := abs_norm_sub_norm_le (embG Complex.I Complex.I_sq (b' ^ m))
      (embG Complex.I Complex.I_sq (c' ^ n))
    rw [← map_sub, show b'^m-c'^n=-(a'^3) by linear_combination heqn',map_neg,norm_neg,
      embG_complex_norm,embG_complex_norm,embG_complex_norm] at t
    exact t
  · have hX := ineq_X hm hn ha0 hb0 hc0 hab'' hac'' hbc'' hreg heqn'
    have hl : xTwoDef a' b' ≤ 151 / 440 := by unfold xTwoDef;split_ifs <;> norm_num
    have h₂ := mul_le_mul_of_nonneg_right hl (show (0:ℝ) ≤ log 2 by linarith [log_two_gt_d9])
    linarith only [h₂,hX]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma XView.gap (h : XView A U V) (k : ℝ) (hk : 1 < k)
    (hd : log V + 4 * log k ≤ log U) :
    rA * (log U - 2/(k^2-1)) - 151/440*log 2 - 9/110*log 3 ≤
      log 2/2 + (1/k + log U/4)/6 + log 3/4 - 0.3028927 := by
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
  have ly := Real.log_le_sub_one_of_pos (show 0 < 1+1/k by positivity)
  have hx := h.log_bound
  unfold rA at hx ⊢
  rw [show (2:ℝ)/(k^2-1)=2*(1/(k^2-1)) by ring]
  linarith only [log_ratio,lx,ls,ly,hx]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma XView.cap135 (h : XView A U V) (hd : log V + 16 * log 2 ≤ log U) :
    log U < 135 * log 2 := by
  have e := h.gap (2^4) (by norm_num) (by rw [log_pow];push_cast;linarith)
  norm_num [rA] at e
  linarith only [e,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma XView.cap137 (h : XView A U V) (hd : log V + 12 * log 2 ≤ log U) :
    log U < 137 * log 2 := by
  have e := h.gap (2^3) (by norm_num) (by rw [log_pow];push_cast;linarith)
  norm_num [rA] at e
  linarith only [e,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

end GaussCross
