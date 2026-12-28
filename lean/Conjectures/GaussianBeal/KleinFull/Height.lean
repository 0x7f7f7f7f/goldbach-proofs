import Conjectures.GaussianBeal.KleinFull.Cross
import Conjectures.GaussianBeal.KleinFull.Measure
import Conjectures.GaussianBeal.CubeLargePair.PairJoin

noncomputable section
namespace GKlein
open Real SeventeenThreeHighMaster GaussDSharp GaussCross
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith

set_option maxHeartbeats 4000000 in
private lemma opposite {A U V : ℝ} (h : XView A U V) (hu : U ≤ A) (hv : V ≤ A) :
    log U < 192 * log 2 ∧ log V < 192 * log 2 := by
  have ha := h.ha
  have up := h.hu
  have vp := h.hv
  have w : Real.sqrt (Real.sqrt V) + Real.sqrt (Real.sqrt U) ≤ 2 * Real.sqrt (Real.sqrt A) := by
    rw [two_mul]
    exact add_le_add (sqrt_le_sqrt (sqrt_le_sqrt hv)) (sqrt_le_sqrt (sqrt_le_sqrt hu))
  have hw := log_le_log (by positivity) w
  rw [log_mul (by norm_num) (by positivity),log_sqrt (by positivity),log_sqrt ha.le] at hw
  have hx := h.log_bound
  unfold rA at hx
  have hi : log A < 192 * log 2 := by
    linarith only [hx,hw,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  exact ⟨(log_le_log up hu).trans_lt hi,(log_le_log vp hv).trans_lt hi⟩

set_option maxHeartbeats 4000000 in
private lemma unbalanced {A U V : ℝ} (h : XView A U V)
    (g : log V + 4 * log (4 / 3) ≤ log U) : log U < 192 * log 2 := by
  have q := h.gap (4/3) (by norm_num) g
  norm_num [rA] at q
  linarith only [q,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

set_option maxHeartbeats 4000000 in
private lemma limits {A U V : ℝ} (h : XView A U V)
    (d : Estimate 0.02484 0.0628922 0 (9/110) U V) :
    log U < 192 * log 2 ∧ log V < 192 * log 2 := by
  have l : log (4/3) = 2 * log 2 - log 3 := by
    rw [log_div (by norm_num) (by norm_num),show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
  rcases le_total U V with hle | hle
  · suffices k : log V < 192 * log 2 from ⟨(log_le_log h.hu hle).trans_lt k,k⟩
    by_cases g : log U + 4 * log (4/3) ≤ log V
    · exact unbalanced h.flip g
    have b := d.uniform h.hu hle
    unfold Charge at b
    linarith only [b,l,g,log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9]
  · suffices k : log U < 192 * log 2 from ⟨k,(log_le_log h.hv hle).trans_lt k⟩
    by_cases g : log V + 4 * log (4/3) ≤ log U
    · exact unbalanced h g
    by_cases f : log V + log 2 ≤ log U
    · have up := h.hu
      have vp := h.hv
      have t : 2 * V ≤ U := by
        rw [← log_le_log_iff (by positivity) up,log_mul (by norm_num) vp.ne']
        linarith only [f]
      have sv : Real.sqrt V ≤ 3 / 4 * Real.sqrt U := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [mul_pow,sq_sqrt vp.le,sq_sqrt up.le]
        linarith only [up,t]
      have p : Real.sqrt U + Real.sqrt V ≤ 2 * (7/8) * Real.sqrt U := by
        linarith only [sv]
      have lp := log_le_log (by positivity) p
      rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by norm_num),
        log_sqrt up.le] at lp
      have cost := Real.log_le_sub_one_of_pos (show (0:ℝ) < 7/8 by norm_num)
      unfold Estimate at d
      linarith only [d,l,g,lp,cost,log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9]
    · have b := d.swap.uniform h.hv hle
      unfold Charge at b
      linarith only [b,f,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

set_option maxHeartbeats 4000000 in
lemma height (a b c : GaussianInt)
    (ha : 2 ≤ gN a) (hb : 2 ≤ gN b) (hc : 2 ≤ gN c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (e : a ^ 3 + b ^ 4 = c ^ 5) :
    gN b ^ 4 < 2 ^ 192 ∧ gN c ^ 5 < 2 ^ 192 := by
  have h := GKleinX.observed a b c ha hb hc hab hac hbc e
  suffices hh : log (gN b ^ 4 : ℕ) < 192 * log 2 ∧ log (gN c ^ 5 : ℕ) < 192 * log 2 from
    ⟨DualHeight.logBound h.hu (by simpa only [Nat.cast_ofNat] using hh.1),
     DualHeight.logBound h.hv (by simpa only [Nat.cast_ofNat] using hh.2)⟩
  by_cases hno : ∀ (i : Qbar) (hi : i ^ 2 = -1),
      ¬ ∃ r : ℚ, r < 0 ∧ embG i hi (b ^ 4) = (r : Qbar) * embG i hi (c ^ 5)
  · exact limits h (G345D.measured a b c 4 5 rfl rfl ha hb hc hab hac hbc e hno)
  push Not at hno
  obtain ⟨i,hi,r,hr,he⟩ := hno
  let σ : Qbar →+* ℂ := Classical.ofNonempty
  have ha' : embG i hi (a ^ 3) = (1 - (r : Qbar)) * embG i hi (c ^ 5) := by
    rw [sub_mul,one_mul,← he,← map_sub,← e,add_sub_cancel_right]
  have n := congrArg (fun z : Qbar => ‖σ z‖) he
  have p := congrArg (fun z : Qbar => ‖σ z‖) ha'
  simp only [map_mul,map_sub,map_one,map_ratCast,embG_map,norm_mul,embG_complex_norm,gN_pow] at n p
  have rp : (r:ℝ) < 0 := by exact_mod_cast hr
  have nr : ‖(r:ℂ)‖ = -(r:ℝ) := by
    rw [← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs,abs_of_neg rp]
  have pr : ‖(1:ℂ) - (r:ℂ)‖ = 1 - (r:ℝ) := by
    rw [← Complex.ofReal_ratCast,← Complex.ofReal_one,← Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
  rw [nr] at n
  rw [pr] at p
  have q : Real.sqrt (gN a ^ 3 : ℕ) =
      Real.sqrt (gN b ^ 4 : ℕ) + Real.sqrt (gN c ^ 5 : ℕ) := by
    rw [p,n]
    ring
  apply opposite h
  · apply (Real.sqrt_le_sqrt_iff h.ha.le).mp
    rw [q]
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  · apply (Real.sqrt_le_sqrt_iff h.ha.le).mp
    rw [q]
    exact le_add_of_nonneg_left (Real.sqrt_nonneg _)

end GKlein
end
