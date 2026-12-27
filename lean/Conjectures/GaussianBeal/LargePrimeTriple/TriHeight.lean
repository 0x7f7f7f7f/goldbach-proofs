import Conjectures.GaussianBeal.LargePrimeTriple.TriMeasure
import Conjectures.GaussianBeal.LargePrimeTriple.TriLine

noncomputable section
namespace Tri
open GaussianBealOdd Real SeventeenThreeHighMaster TriSharp

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def cap (n : ℕ) : ℕ := if 11 ≤ n then 61 else 77

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma boundLog {U V : ℝ} {n : ℕ} (hn : 7 ≤ n) (hu : 0 < U) (hv : 1 ≤ V)
    (hvu : Real.sqrt V ≤ 2*Real.sqrt U) (huv : Real.sqrt U ≤ 2*Real.sqrt V)
    (d : Estimate rB (rC n) (d2 n) (19/110) U V) : log V < (cap n : ℝ)*log 2 := by
  have v0 : 0 < V := by linarith
  have h1 := log_le_log (by positivity) huv
  have ratio : (Real.sqrt U + Real.sqrt V)^2 ≤ (3^2/2)*Real.sqrt U*Real.sqrt V := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hvu) (sub_nonneg.mpr huv)]
  have h2 := log_le_log (by positivity) ratio
  rw [log_mul (by norm_num) (by positivity),log_sqrt hu.le,log_sqrt v0.le] at h1
  rw [log_pow,log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_div (by norm_num) (by norm_num), log_pow,log_sqrt hu.le,log_sqrt v0.le] at h2
  norm_num only [Nat.cast_ofNat] at h2
  unfold Estimate rB at d
  unfold cap
  split_ifs with hn11 <;> norm_num only [Nat.cast_ofNat]
  · have r : 0.0743 ≤ rC n := by unfold rC; split_ifs <;> first | norm_num1; done | omega
    have x : d2 n ≤ 0.34 := by unfold d2; split_ifs <;> first | norm_num1; done | omega
    have rv := mul_le_mul_of_nonneg_right r (log_nonneg hv)
    have xx := mul_le_mul_of_nonneg_right x (log_nonneg (show (1:ℝ) ≤ 2 by norm_num))
    linarith only [d,h1,h2,rv,xx,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  · have r : 0.0702 ≤ rC n := by unfold rC; split_ifs <;> first | norm_num1; done | omega
    have x : d2 n ≤ 0.367 := by unfold d2; split_ifs <;> first | norm_num1; done | omega
    have rv := mul_le_mul_of_nonneg_right r (log_nonneg hv)
    have xx := mul_le_mul_of_nonneg_right x (log_nonneg (show (1:ℝ) ≤ 2 by norm_num))
    linarith only [d,h1,h2,rv,xx,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem maxBound {a b c : G} {l m n : Nat}
    (hl : 5 ≤ l) (hm : 7 ≤ m) (hn : 7 ≤ n)
    (ol : Odd l) (om : Odd m) (s : Solution a b c l m n) (free : Free l m n)
    (ab : N a ^ l ≤ N b ^ m) (ac : N a ^ l ≤ N c ^ n) :
    N c ^ n < 2^(cap n) := by
  have h := measured a b c l m n hl hm (by omega) ol om
    s.ha s.hb s.hc s.ab s.ac s.bc s.eqn free
  have h1 := norm_add_le (embG Complex.I Complex.I_sq (a^l)) (embG Complex.I Complex.I_sq (b^m))
  rw [← map_add, s.eqn, embG_complex_norm, embG_complex_norm, embG_complex_norm,
    gN_pow,gN_pow,gN_pow] at h1
  have h2 := norm_sub_le (embG Complex.I Complex.I_sq (c^n)) (embG Complex.I Complex.I_sq (a^l))
  rw [← map_sub, show c^n-a^l=b^m by rw [← s.eqn];ring, embG_complex_norm, embG_complex_norm,
    embG_complex_norm,gN_pow,gN_pow,gN_pow] at h2
  change gN a ^ l ≤ gN b ^ m at ab
  change gN a ^ l ≤ gN c ^ n at ac
  have hab := Real.sqrt_le_sqrt (Nat.cast_le (α:=ℝ) |>.mpr ab)
  have hac := Real.sqrt_le_sqrt (Nat.cast_le (α:=ℝ) |>.mpr ac)
  have ub : 0 < gN b ^ m := pow_pos (lt_of_lt_of_le (by decide : 0 < 2) s.hb) _
  have vc : 0 < gN c ^ n := pow_pos (lt_of_lt_of_le (by decide : 0 < 2) s.hc) _
  have v0 : (0:ℝ) < (gN c ^ n : ℕ) := by exact_mod_cast vc
  have logv := boundLog hn (by exact_mod_cast ub)
    (by exact_mod_cast (Nat.succ_le_of_lt vc : 1 ≤ gN c ^ n))
    (by linarith only [hab,h1]) (by linarith only [hac,h2]) h
  have lt : log ((gN c ^ n : ℕ) : ℝ) < log ((2:ℝ)^(cap n)) := by rw [log_pow]; simpa only [Nat.cast_ofNat] using logv
  change gN c ^ n < 2^(cap n)
  exact_mod_cast (log_lt_log_iff v0 (pow_pos (by norm_num : (0:ℝ)<2) (cap n))).mp lt

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem commute {a b c : G} {l m n : ℕ} (s : Solution a b c l m n) : Solution b a c m l n :=
  ⟨s.hb,s.ha,s.hc,s.hy,s.hx,s.hz,s.ab.symm,s.bc,s.ac,by rw [add_comm]; exact s.eqn⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem turn {a b c : G} {l m n : ℕ} (ol : Odd l) (s : Solution a b c l m n) :
    Solution (-a) c b l n m := by
  refine ⟨by simpa using s.ha,s.hc,s.hb,s.hx,s.hz,s.hy,s.ac.neg_left,s.ab.neg_left,s.bc.symm,?_⟩
  rw [ol.neg_pow, ← s.eqn]
  ring

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem large {a b c : G} {l m n : Nat} (hl : 7 ≤ l) (hm : 7 ≤ m) (hn : 7 ≤ n)
    (pl : l.Prime) (pm : m.Prime) (pn : n.Prime) (s : Solution a b c l m n)
    (le : N b ^ m ≤ N c ^ n) : N c ^ n < 2^(cap n) := by
  have ol := pl.odd_of_ne_two (by omega)
  have om := pm.odd_of_ne_two (by omega)
  have on' := pn.odd_of_ne_two (by omega)
  rcases le_total (N a ^ l) (N b ^ m) with hi|hi
  · refine maxBound (by omega) hm hn ol om s ?_ hi (hi.trans le)
    intro x y z
    exact TriLine.area (a:=x) (b:=y) (c:=z) hl pl hm hn pm pn (by omega) on'
  · refine maxBound (by omega) hl hn om ol (commute s) ?_ hi le
    intro x y z
    exact TriLine.area (a:=x) (b:=y) (c:=z) hm pm hl hn pl pn (by omega) on'

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem boundPair {a b c : G} {l m n : Nat} (hl : 7 ≤ l) (hm : 11 ≤ m) (hn : 11 ≤ n)
    (pl : l.Prime) (pm : m.Prime) (pn : n.Prime) (s : Solution a b c l m n) :
    N b ^ m < 2^61 ∧ N c ^ n < 2^61 := by
  rcases le_total (N b ^ m) (N c ^ n) with h|h
  · have t := large hl (by omega) (by omega) pl pm pn s h
    rw [cap,if_pos hn] at t
    exact ⟨lt_of_le_of_lt h t,t⟩
  · have t := large hl (by omega) (by omega) pl pn pm (turn (pl.odd_of_ne_two (by omega)) s) h
    rw [cap,if_pos hm] at t
    exact ⟨t,lt_of_le_of_lt h t⟩

end Tri
