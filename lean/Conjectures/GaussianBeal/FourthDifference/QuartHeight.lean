import Conjectures.GaussianBeal.FourthDifference.QuartGlobal
import Conjectures.GaussianBeal.FourthDifference.GBLineCore

noncomputable section
namespace QuarticBound
open GaussianBealOdd Real SeventeenThreeHighMaster

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma estimate (a b : G) : N (a+b) ≤ 2*(N a + N b) := by
  have h : (N (a+b) : ℤ) + N (a-b) = 2*((N a:ℤ)+N b) := by
    rw [N_cast,N_cast,N_cast,N_cast,Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_sub,Zsqrtd.im_sub]
    ring
  omega

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem cap {A B C : ℝ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (le : (B ≤ A ∧ C ≤ 4*A) ∨ (C ≤ A ∧ B ≤ 4*A))
    (H : rate4 * log A - (17/44)*log 2 - (9/110)*log 3 ≤
      log 2 / 2 + log (Real.sqrt (Real.sqrt C) + Real.sqrt (Real.sqrt B)) / 6 +
        log 3 / 4 - 0.3028927) : A < 2 ^ 118 := by
  have bound {z : ℝ} (hz : z ≤ 4*A) :
      Real.sqrt (Real.sqrt z) ≤ 3/2 * Real.sqrt (Real.sqrt A) := by
    have hl : Real.sqrt z ≤ 2*Real.sqrt A := by
      apply (Real.sqrt_le_iff).mpr
      rw [mul_pow,Real.sq_sqrt ha.le]
      exact ⟨by positivity,by linarith⟩
    apply (Real.sqrt_le_iff).mpr
    rw [mul_pow,Real.sq_sqrt (Real.sqrt_nonneg _)]
    exact ⟨by positivity,by linarith only [hl,Real.sqrt_nonneg A]⟩
  have lim : Real.sqrt (Real.sqrt C) + Real.sqrt (Real.sqrt B) ≤
      5/2 * Real.sqrt (Real.sqrt A) := by
    rcases le with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
      linarith only [Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h1),bound h2]
  have l := Real.log_le_log (by positivity) lim
  rw [log_mul (by positivity) (by positivity), log_sqrt (Real.sqrt_nonneg _), log_sqrt ha.le] at l
  have h5 : log (5/2) ≤ log 2 + 1/4 := by
    rw [show (5:ℝ)/2 = 2*(5/4) by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 5/4 by norm_num)]
  apply (Real.log_lt_log_iff ha (by positivity : (0:ℝ) < 2^118)).mp
  rw [Real.log_pow, Nat.cast_ofNat]
  unfold rate4 at H
  linarith only [H,l,h5,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

variable {a b c Y : G} {l m n : ℕ}

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem ordered (hl : 4 ≤ l) (hm : 4 ≤ m) (hn : 4 ≤ n)
    (ha : 2 ≤ N a) (hb : 2 ≤ N b) (hc : 2 ≤ N c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (reg : FiveN.Regular c n) (oa : ¬2 ∣ N a) (divisor : 2 ∣ N b ∨ 2 ∣ N c)
    (sg : Y = b^m ∨ Y = -(b^m)) (eq : a^l+Y=c^n)
    (le : N b^m ≤ N a^l ∨ N c^n ≤ N a^l) :
    N a^l < 2^120 ∧ N b^m < 2^120 ∧ N c^n < 2^120 := by
  have a0 := ((nontrivial_iff _).mp ha).1
  have b0 := ((nontrivial_iff _).mp hb).1
  have c0 := ((nontrivial_iff _).mp hc).1
  have yN : N Y = N b^m := by rcases sg with rfl|rfl <;> simp
  have h1 := estimate (a^l) Y
  rw [eq,N_pow,N_pow,yN] at h1
  have h2 := estimate (c^n) (-(a^l))
  rw [show c^n+ -(a^l) = Y by linear_combination -eq, yN, N_pow, N_neg, N_pow] at h2
  have hle : (N b^m ≤ N a^l ∧ N c^n ≤ 4*N a^l) ∨
      (N c^n ≤ N a^l ∧ N b^m ≤ 4*N a^l) := by omega
  have cmp := compare4 hl hm hn a0 b0 c0 hab hac hbc reg oa divisor sg eq
  change rate4 * log (N (a ^ l) : ℝ) - (17/44) * log 2 - 9 / 110 * log 3 ≤
      log 2 / 2 + log (Real.sqrt (Real.sqrt (N (c ^ n) : ℝ)) +
        Real.sqrt (Real.sqrt (N Y : ℝ))) / 6 + log 3 / 4 - 0.3028927 at cmp
  rw [N_pow,N_pow,yN] at cmp
  have u : 0 < N a := by omega
  have v : 0 < N b := by omega
  have w : 0 < N c := by omega
  have h : N a^l < 2^118 := by
    have z := cap (A:=((N a^l:ℕ):ℝ)) (B:=((N b^m:ℕ):ℝ)) (C:=((N c^n:ℕ):ℝ))
      (by positivity) (by positivity) (by positivity) (by exact_mod_cast hle) cmp
    exact_mod_cast z
  omega

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma regular_of_im (hi : (2:ℤ) ∣ (c^n).im) : FiveN.Regular c n := by
  by_cases h : 2 ∣ gN c
  · exact .inr h
  have hn : ¬2 ∣ gN (c^n) := by
    rw [gN_pow]
    exact fun hd => h (Nat.prime_two.dvd_of_dvd_pow hd)
  exact .inl ⟨h, fun hr => hn (two_dvd_gN_iff.mpr (dvd_sub hr hi)), hi⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma im_four (z : G) : (2:ℤ) ∣ (z^4).im := by
  rw [show (4:ℕ) = 2*2 by decide, pow_mul]
  exact ⟨(z^2).re * (z^2).im,by simp [sq];ring⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma two_div_a_or_b {a b c : GaussianInt} {l m n : ℕ} (hl : 4 ≤ l) (hm : 4 ≤ m)
    (hc2 : ¬ 2 ∣ gN c) (heqn : a ^ l + b ^ m = c ^ n) :
    (2 ∣ gN a ∧ ¬ 2 ∣ gN b) ∨ (2 ∣ gN b ∧ ¬ 2 ∣ gN a) := by
  have h1i_not_c : ¬ (⟨1, 1⟩ : GaussianInt) ∣ c := mt one_add_i_dvd_iff.mp hc2
  have hodd_pow (z : GaussianInt) (m : ℕ) (h : ¬ 2 ∣ gN z) : ¬ 2 ∣ gN (z ^ m) := by
    rw [gN_pow]
    exact fun hd => h (Nat.prime_two.dvd_of_dvd_pow hd)
  have hc_odd : ¬ 2 ∣ gN (c ^ n) := hodd_pow c n hc2
  by_cases ha2 : 2 ∣ gN a
  · left; refine ⟨ha2, ?_⟩
    intro hb2
    apply hc_odd
    rw [← heqn]
    have h1 := one_add_i_dvd_iff.mpr ha2
    have h2 := one_add_i_dvd_iff.mpr hb2
    exact one_add_i_dvd_iff.mp (dvd_add (dvd_pow h1 (by omega)) (dvd_pow h2 (by omega)))
  · right; refine ⟨?_, ha2⟩
    by_contra hb2
    have hpar (z : GaussianInt) (h : ¬ 2 ∣ gN z) : (z.re - z.im) % 2 = 1 := by
      have hnd : ¬ (2 : ℤ) ∣ (z.re - z.im) := mt two_dvd_gN_iff.mpr h
      omega
    have h1 := hpar (a ^ l) (hodd_pow a l ha2)
    have h2 := hpar (b ^ m) (hodd_pow b m hb2)
    have h3 := hpar (c ^ n) hc_odd
    have hre : (c ^ n).re = (a ^ l).re + (b ^ m).re := by rw [← heqn]; rfl
    have him : (c ^ n).im = (a ^ l).im + (b ^ m).im := by rw [← heqn]; rfl
    omega

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem all_bound (s : Solution a b c l m n) (hl : 4 ≤ l) (hm : 4 ≤ m) (hn : 4 ≤ n)
    (ra : FiveN.Regular a l) (rb : FiveN.Regular b m) (rc : FiveN.Regular c n) :
    N a^l < 2^120 ∧ N b^m < 2^120 ∧ N c^n < 2^120 := by
  by_cases h : 2 ∣ gN c
  · have oa := not_two_dvd_both s.ac.symm h
    have ob := not_two_dvd_both s.bc.symm h
    rcases le_total (N b^m) (N a^l) with le|le
    · exact ordered hl hm hn s.ha s.hb s.hc s.ab s.ac s.bc rc oa (.inr h)
        (.inl rfl) s.eqn (.inl le)
    · obtain ⟨y,x,z⟩ := ordered hm hl hn s.hb s.ha s.hc s.ab.symm s.bc s.ac rc ob
        (.inr h) (.inl rfl) ((add_comm _ _).trans s.eqn) (.inl le)
      exact ⟨x,y,z⟩
  rcases two_div_a_or_b hl hm h s.eqn with ⟨ha,ob⟩|⟨hb,oa⟩
  · rcases le_total (N c^n) (N b^m) with le|le
    · obtain ⟨y,x,z⟩ := ordered hm hl hn s.hb s.ha s.hc s.ab.symm s.bc s.ac rc ob
        (.inl ha) (.inl rfl) ((add_comm _ _).trans s.eqn) (.inr le)
      exact ⟨x,y,z⟩
    · obtain ⟨z,x,y⟩ := ordered hn hl hm s.hc s.ha s.hb s.ac.symm s.bc.symm s.ab rb h
        (.inl ha) (.inr rfl) (by linear_combination -s.eqn) (.inr le)
      exact ⟨x,y,z⟩
  · rcases le_total (N c^n) (N a^l) with le|le
    · exact ordered hl hm hn s.ha s.hb s.hc s.ab s.ac s.bc rc oa
        (.inl hb) (.inl rfl) s.eqn (.inr le)
    · obtain ⟨z,y,x⟩ := ordered hn hm hl s.hc s.hb s.ha s.bc.symm s.ac.symm s.ab.symm ra h
        (.inl hb) (.inr rfl) (by linear_combination -s.eqn) (.inr le)
      exact ⟨x,y,z⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem difference (s : Solution a b c l 4 4) (hl : 5 ≤ l) :
    N a^l < 2^120 ∧ N b^4 < 2^120 ∧ N c^4 < 2^120 := by
  refine all_bound s (by omega) le_rfl le_rfl (regular_of_im ?_)
    (regular_of_im (im_four b)) (regular_of_im (im_four c))
  rw [show a^l=c^4-b^4 by linear_combination s.eqn,Zsqrtd.im_sub]
  exact dvd_sub (im_four _) (im_four _)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem addition (s : Solution a b c 4 4 n) (hn : 5 ≤ n) :
    N a^4 < 2^120 ∧ N b^4 < 2^120 ∧ N c^n < 2^120 := by
  refine all_bound s le_rfl le_rfl (by omega) (regular_of_im (im_four a))
    (regular_of_im (im_four b)) (regular_of_im ?_)
  rw [←s.eqn,Zsqrtd.im_add]
  exact dvd_add (im_four _) (im_four _)

end QuarticBound
