import Conjectures.Goldbach.Ogp01AnglesTypical.Book009Series
import Conjectures.Goldbach.Ogp01AnglesTypical.Book017Hecke
import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup022
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Typical.Step
section
noncomputable section
open Finset Filter OGP.Gain.Pairs HolShift.Prime
open scoped Real Classical ArithmeticFunction
open Real (log exp)
namespace GLPrime.Law.Mean
variable {z : ℂ} {x y B C : ℝ} {s t q a b m n p d : ℕ}
variable {u v h l r L T : ℝ}
structure Step (h l u r L : ℝ) : Prop where
  lp : 0 < L
  hp : 0 ≤ h
  rp : 0 ≤ r
  scale : h/L ≤ r
  first : h ≤ l
  second : l ≤ u
  gap : u-h ≤ 2*r
  square : u^2 ≤ 2*r
  short : 2*u ≤ 1
lemma log_gap (hx : 0 < x) (h : x ≤ y) :
    (y-x)/y ≤ log y-log x ∧ log y-log x ≤ (y-x)/x := by
  have hy := hx.trans_le h
  rw [← Real.log_div hy.ne' hx.ne']
  constructor
  · refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos (by positivity))
    rw [inv_div];field_simp
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp)
lemma log_pair (hl : 1 ≤ L) (ht : L ≤ T) (hs : T-L ≤ 1/2) :
    (T-L)/T ≤ log T-log L ∧ log T-log L ≤ (T-L)/T + (1/L-1/T) ∧
    (log T-log L)^2 ≤ 2*(1/L-1/T) ∧ 2*(log T-log L) ≤ 1 := by
  have hl' := zero_lt_one.trans_le hl
  have ht' := hl'.trans_le ht
  obtain ⟨ha,hb⟩ := log_gap hl' ht
  have hv := sub_nonneg.mpr ht
  have he : 0 ≤ 1/L-1/T := sub_nonneg.mpr (one_div_le_one_div_of_le hl' ht)
  refine ⟨ha,hb.trans ?_,(sq_le_sq₀ (sub_nonneg.mpr (Real.log_le_log hl' ht)) (by positivity)).mpr hb
    |>.trans ?_,?_⟩
  · rw [show (T-L)/L = (T-L)/T+(T-L)*(1/L-1/T) by field_simp;ring]
    exact add_le_add_right (mul_le_of_le_one_left he (by linarith)) _
  · have hq : (T-L)*T ≤ 2*L :=
      (mul_le_mul_of_nonneg_right hs ht'.le).trans (by linarith)
    have hw := mul_le_mul_of_nonneg_right hq hv
    field_simp
    linarith only [hw]
  linarith only [hb,div_le_self hv hl,hs]
lemma log_step (hx : 2 ≤ x) (hl : 1 ≤ log x) :
    Step (1/(x+1)/log (x+1)) ((log (x+1)-log x)/log (x+1))
      (log (log (x+1)) - log (log x)) (1/log x-1/log (x+1)) (log x) := by
  have hp : 0 < x := by linarith
  have hL := zero_lt_one.trans_le hl
  have ht := Real.log_le_log hp (by linarith : x ≤ x+1)
  have hT := hL.trans_le ht
  obtain ⟨h₁,h₂⟩ := log_gap hp (by linarith : x ≤ x+1)
  rw [add_sub_cancel_left] at h₁ h₂
  have he := h₂.trans ((one_div_le_one_div_of_le (by norm_num) hx))
  obtain ⟨ha,hb,hc,hd⟩ := log_pair hl ht he
  have hu := div_le_div_of_nonneg_right h₁ hT.le
  have hm : (log (x+1)-log x)/log (x+1)/log x = 1/log x-1/log (x+1) := by
    field_simp
  have hr := (div_le_div_of_nonneg_right hu hL.le).trans_eq hm
  refine ⟨hL,by positivity,by exact (by positivity : 0 ≤ 1/(x+1)/log (x+1)/log x).trans hr,
    hr,hu,ha,?_,hc,hd⟩
  have hw : (log (x+1)-log x)/log (x+1) - 1/(x+1)/log (x+1) ≤
      1/(x+1)/log (x+1)/log x := by
    rw [← sub_div,div_right_comm (1/(x+1))]
    refine div_le_div_of_nonneg_right ?_ hT.le
    refine (sub_le_sub h₂ le_rfl).trans ?_
    rw [show 1/x-1/(x+1) = 1/(x+1)/x by field_simp;ring]
    exact div_le_div_of_nonneg_left (by positivity) hL (Real.log_le_self hp.le)
  linarith only [hw,hb,hr]
lemma Step.exp (e : Step h l u r L) (hz : ‖z‖ = 1) :
    ‖poisson u z - 1 - (z*h-l)‖ ≤ 14*r := by
  have hu := e.hp.trans (e.first.trans e.second)
  have hw : ‖(z-1)*(u:ℂ)‖ ≤ 2*u := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hu]
    exact mul_le_mul_of_nonneg_right (Trunc.unit_bound hz) hu
  have ht := (Complex.norm_exp_sub_one_sub_id_le (hw.trans e.short)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hw 2)
  rw [show poisson u z - 1 - (z*h-l) = (Complex.exp ((z-1)*u) - 1 - (z-1)*u) +
    (z*((u-h:ℝ):ℂ) - ((u-l:ℝ):ℂ)) by simp only [poisson,Complex.ofReal_sub]; ring]
  refine (norm_add_le _ _).trans ((add_le_add ht (norm_sub_le _ _)).trans ?_)
  rw [norm_mul,hz,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg
    (sub_nonneg.mpr (e.first.trans e.second)),Real.norm_of_nonneg (sub_nonneg.mpr e.second)]
  linarith only [e.square,e.gap,e.first,e.rp]
end GLPrime.Law.Mean
end
end

-- Typical.Evolve
section
noncomputable section
open Finset Filter OGP.Gain.Pairs HolShift.Prime
open scoped Real Classical ArithmeticFunction
open Real (log exp)
namespace GLPrime.Law.Mean
variable {z : ℂ} {x y B C : ℝ} {s t q a b m n p d : ℕ}
variable {h l u r L : ℝ}
lemma Step.evolve {a b : ℂ} (e : Step h l u r L) (hz : ‖z‖ = 1)
    (hC : 1 ≤ C) (ha : ‖a‖ ≤ 3) (hb : ‖b-z*a‖ ≤ (C+1)/L) :
    ‖a + h*b - l*a - poisson u z*a‖ ≤ (C+43)*r := by
  rw [show a + h*b - l*a - poisson u z*a =
    (h:ℂ)*(b-z*a)-(poisson u z-1-(z*h-l))*a by ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg e.hp]
  refine (add_le_add (mul_le_mul_of_nonneg_left hb e.hp)
    (mul_le_mul (e.exp hz) ha (norm_nonneg _) (by linarith [e.rp]))).trans ?_
  rw [show h*((C+1)/L) = (C+1)*(h/L) by ring]
  linarith only [mul_le_mul_of_nonneg_left e.scale (by linarith : 0 ≤ C+1)]
lemma step_d (h : Law1 C) (hC : 1 ≤ C) (hz : ‖z‖ = 1) (hn : 2 ≤ (n:ℝ))
    (hl : 1 ≤ log n) :
    ‖D z ↑(n+1)-poisson (center ↑(n+1)-center n) z*D z n‖ ≤
      (C+43)*(1/log n-1/log ↑(n+1)) := by
  have hn₀ : 0 < n := Nat.cast_pos.mp (by linarith : 0 < (n:ℝ))
  have ht : 1 ≤ (n:ℝ) := by linarith
  have hl₀ := zero_lt_one.trans_le hl
  rw [recurrence z hn₀ hl₀]
  simp only [center,Nat.cast_add,Nat.cast_one]
  exact (log_step hn hl).evolve hz hC (norm_d hz ht hl) (h.diff hz ht hl₀)
lemma concat (x y v : ℝ) (z : ℂ) :
    poisson (x-y) z * poisson (y-v) z = poisson (x-v) z := by
  rw [poisson,poisson,poisson,← Complex.exp_add]
  congr 1
  push_cast
  ring
theorem propagation (h : Law1 C) (hC : 1 ≤ C) (hz : ‖z‖ = 1)
    (hs : 2 ≤ (s:ℝ)) (hl : 1 ≤ log s) (hn : s ≤ n) :
    ‖D z n - poisson (center n-center s) z * D z s‖ ≤
      (C+43)*(1/log s-1/log n) := by
  induction n,hn using Nat.le_induction with
  | base => simp [poisson]
  | succ n hn ih =>
    have hn' := hs.trans (Nat.cast_le.mpr hn)
    have hp : 0 < (n:ℝ) := by linarith
    have hl' := hl.trans (Real.log_le_log (by linarith) (Nat.cast_le.mpr hn))
    have hc : center n ≤ center ↑(n+1) := by
      unfold center
      apply Real.log_le_log (by linarith)
      exact Real.log_le_log hp (Nat.cast_le.mpr (Nat.le_succ n))
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (step_d h hC hz hn' hl') (d:=(C+43)*(1/log s-1/log n)) ?_).trans_eq (by ring))
    rw [← concat _ (center n) (center s),mul_assoc,← mul_sub,norm_mul,bernorm]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (damp_one hz (sub_nonneg.mpr hc))).trans ih
lemma approach (h : Law1 C) (hC : 1 ≤ C) (hz : ‖z‖ = 1)
    (hs : 2 ≤ (s:ℝ)) (hl : 1 ≤ log s) (hn : s ≤ n) :
    ‖U z n - z*(poisson (center n-center s) z * D z s)‖ ≤ (C+43)/log s := by
  have hs' : 0 < (s:ℝ) := by linarith
  have hn' := hs.trans (Nat.cast_le.mpr hn)
  have hl' := hl.trans (Real.log_le_log hs' (Nat.cast_le.mpr hn))
  have hd := h.diff hz (by linarith : 1 ≤ (n:ℝ)) (zero_lt_one.trans_le hl')
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hd
    (d:=(C+43)*(1/log s-1/log n)) ?_).trans ?_)
  · rw [← mul_sub,norm_mul,hz,one_mul]
    exact propagation h hC hz hs hl hn
  simp only [div_eq_mul_inv,one_mul]
  linarith only [inv_nonneg.mpr (by linarith : 0 ≤ log n)]
lemma initial_error (hz : ‖z‖ = 1) (hy : 0 ≤ y) (ht : y/2 ≤ u)
    (s : ℕ) :
    ‖z*(poisson u z * D z s) - poisson y z‖ ≤
      damp (y/2) z * (‖D z s-1‖+‖z-1‖*(1+2*|u-y|)) := by
  have he : ‖poisson u z‖ ≤ damp (y/2) z := (bernorm z _).le.trans (damp_mono hz ht)
  have ha : ‖poisson y z‖ ≤ damp (y/2) z :=
    (bernorm z _).le.trans (damp_mono hz (by linarith))
  have hb : ‖poisson u z-poisson y z‖ ≤ 2*(‖z-1‖*|u-y|)*damp (y/2) z := by
    refine (exp_difference he ha).trans_eq ?_
    rw [← mul_sub,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [show z*(poisson u z*D z s) - poisson y z =
      poisson u z*(z*(D z s-1)+(z-1))+(poisson u z-poisson y z) by ring]
  refine (norm_add_le _ _).trans ((add_le_add (b:=damp (y/2) z *
    (‖D z s-1‖+‖z-1‖)) ?_ hb).trans_eq (by ring))
  rw [norm_mul]
  refine mul_le_mul he ((norm_add_le _ _).trans ?_) (norm_nonneg _) (damp_nn _ _)
  rw [norm_mul,hz,one_mul]
end GLPrime.Law.Mean
end
end

-- Typical.First
section
noncomputable section
open Finset Filter OGP.Gain.Pairs HolShift.Prime
open scoped Real Classical ArithmeticFunction
open Real (log exp)
namespace GLPrime.Law.Mean
variable {z : ℂ} {x y B C : ℝ} {s t q a b m n p d : ℕ}
open GLPrime.Law.Trunc
open OGP.Model hiding tilt tilt_pos
variable {P S : Finset ℕ}
lemma powers (hs : smooth P n) : powerSum P n = omega n := by
  rw [omega_sum,powerSum]
  symm
  apply sum_subset hs.2
  intro p _ hp
  by_contra ha
  exact hp (by rwa [← Nat.support_factorization,Finsupp.mem_support_iff])
lemma norm_big (P : Finset ℕ) (n : ℕ) : 1 ≤ ‖weight P (-1) n‖ := by
  rw [weight,profile,norm_prod]
  refine one_le_prod₀ (fun p _ => ?_)
  cases n.factorization p with
  | zero => simp [Trunc.diff]
  | succ j =>
    rw [diff_norm (by simp : ‖(-1:ℂ)‖=1)]
    norm_num [show (-1:ℂ)-1 = -(2:ℂ) by norm_num]
lemma tilt_le (hs : smooth P n) :
    tilt^(omega n)/n ≤ charge P (-1) n := by
  have hp := hs.1
  have hq := Nat.totient_pos.mpr hp
  have ht := tilt_pos
  rw [charge,powers hs]
  refine div_le_div₀ (by positivity) ?_ (by positivity) (by exact_mod_cast Nat.totient_le n)
  exact le_mul_of_one_le_left (by positivity) (norm_big P n)
lemma tilt_sum (hs : PrimeSet P) (h : ∀ n ∈ S, smooth P n) :
    (∑ n ∈ S, tilt^(omega n)/n) ≤ exp (16 * unionMass plain P) :=
  (sum_le_sum fun n hn => tilt_le (h n hn)).trans (rankin hs h (by simp : ‖(-1:ℂ)‖=1))
lemma omega_point (j : ℕ) (y : ℝ) :
    (j:ℝ) ≤ 64*y + 4*exp (-(16*y))*tilt^j := by
  have ht : (1/4:ℝ) ≤ log tilt := by
    exact le_trans (by norm_num [tilt]) (Real.one_sub_inv_le_log_of_pos tilt_pos)
  have he := Real.add_one_le_exp (-(16*y)+↑j*log tilt)
  rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log tilt_pos] at he
  linarith only [he,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) j)]
lemma omega_sum_on (hs : PrimeSet P) (h : ∀ n ∈ S, smooth P n) :
    (∑ n ∈ S, (omega n:ℝ)/n) ≤
    64*unionMass plain P*(∑ n ∈ S, (n:ℝ)⁻¹)+4 := by
  let M := unionMass plain P
  refine (sum_le_sum (g:=fun n : ℕ => 64*M*(n:ℝ)⁻¹+4*exp (-(16*M))*(tilt^omega n/n))
    fun n _ => ?_).trans ?_
  · exact (div_le_div_of_nonneg_right (omega_point (omega n) M)
      (Nat.cast_nonneg (α:=ℝ) n)).trans_eq (by ring)
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (tilt_sum hs h)
    (by positivity : 0 ≤ 4*exp (-(16*M)))).trans_eq
      (by rw [mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]))
lemma smooth_seq (hx : 0 ≤ x) (hn : n ∈ seq x) : smooth (primes x) n := by
  obtain ⟨hn,he⟩ := (mem_seq hx).mp hn
  refine ⟨hn,fun p hp => ?_⟩
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  exact (mem_primes hx).mpr ⟨hp,(Nat.cast_le.mpr (Nat.le_of_dvd hn hd)).trans he⟩
lemma omega_bound :
    ∀ᶠ x in atTop, (∑ n ∈ seq x, (omega n:ℝ)/n) ≤ 260 * center x * log x := by
  obtain ⟨C,_,h⟩ := plain_mertens
  filter_upwards [h,eventually_ge_atTop (1:ℝ),OGP.Gain.Pairs.center_top.eventually_ge_atTop C,
    OGP.Gain.Pairs.center_top.eventually_ge_atTop 1,Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with x h hx hc ht hl
  have ht' := zero_lt_one.trans_le ht
  have hl' := zero_lt_one.trans_le hl
  have ha := omega_sum_on (primeSet_primes x)
    (fun n hn => smooth_seq (zero_le_one.trans hx) hn)
  refine ha.trans ?_
  change 64*_*reciprocal x+4 ≤ _
  have hr : 0 ≤ reciprocal x := by unfold reciprocal; positivity
  have he : unionMass plain (primes x) ≤ 2*center x := by linarith [(abs_le.mp h).2]
  have hy : reciprocal x ≤ 2*log x := by linarith [(reciprocal_bounds hx).2]
  refine (add_le_add_left (mul_le_mul (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 64)) hy hr (by positivity)) _).trans ?_
  linarith [one_le_mul_of_one_le_of_one_le ht hl]
end GLPrime.Law.Mean
end
end

-- Typical.Initial
section
noncomputable section
open Finset Filter OGP.Gain.Pairs HolShift.Prime
open scoped Real Classical ArithmeticFunction
open Real (log exp)
namespace GLPrime.Law.Mean
variable {z : ℂ} {x y B C : ℝ} {s t q a b m n p d : ℕ}
lemma unit_power (hz : ‖z‖ = 1) (j : ℕ) :
    ‖z^j-1‖ ≤ ‖z-1‖*j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,show z^j*z-1 = z^j*(z-1)+(z^j-1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_pow,hz,one_pow,one_mul,Nat.cast_add,Nat.cast_one]
    linarith
lemma start_a (hz : ‖z‖ = 1) (x : ℝ) :
    ‖A z x - reciprocal x‖ ≤ ‖z-1‖*(∑ n ∈ seq x, (omega n:ℝ)/n) := by
  rw [A,reciprocal,Complex.ofReal_sum,← sum_sub_distrib,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  rw [Complex.ofReal_inv,Complex.ofReal_natCast,← one_div]
  rw [← sub_div,norm_div,Complex.norm_natCast,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (unit_power hz _) (Nat.cast_nonneg _)
lemma start_d :
    ∀ᶠ x in atTop, ∀ z : ℂ, ‖z‖ = 1 →
      ‖D z x-1‖ ≤ 260*center x*‖z-1‖ + 2/log x := by
  filter_upwards [omega_bound,eventually_gt_atTop (1:ℝ)] with x ho hx z hz
  have hp := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hd : (log x:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have he : ‖(reciprocal x:ℂ)-log x‖ ≤ 1 := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (reciprocal_bounds hx.le).1)]
    linarith only [(reciprocal_bounds hx.le).2]
  rw [D,div_sub_one hd,show A z x - U z x - (log x:ℂ) =
      (A z x-reciprocal x)+((reciprocal x:ℂ)-log x-U z x) by ring,
    norm_div,Complex.norm_real,Real.norm_of_nonneg hl.le,div_le_iff₀ hl]
  refine (norm_add_le _ _).trans ((add_le_add ((start_a hz x).trans
    (mul_le_mul_of_nonneg_left ho (norm_nonneg _)))
    ((norm_sub_le _ _).trans (add_le_add he (norm_u hz hp)))).trans_eq ?_)
  field_simp
  ring
def start (y : ℝ) := ⌊exp (y^2)⌋₊ + 1
lemma start_bounds (hy : 2 ≤ y) :
    y^2 ≤ log (start y) ∧ log (start y) ≤ y^3 := by
  have h₁ : exp (y^2) ≤ (start y:ℝ) := by
    rw [start,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have h₂ : (start y:ℝ) ≤ exp (y^2) * exp 1 := by
    have hu : 1 ≤ exp (y^2) := Real.one_le_exp (by positivity)
    rw [start,Nat.cast_add,Nat.cast_one]
    have hh := Nat.floor_le (Real.exp_pos (y^2)).le
    linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos (y^2)).le,hu,hh]
  refine ⟨(Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h₁)).mpr h₁,?_⟩
  rw [← Real.exp_add] at h₂
  refine ((Real.log_le_iff_le_exp ((Real.exp_pos _).trans_le h₁)).mpr h₂).trans ?_
  nlinarith only [hy,mul_le_mul_of_nonneg_right hy (sq_nonneg y)]
lemma start_top : Tendsto (fun y : ℝ => (start y:ℝ)) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (Real.tendsto_exp_atTop.comp (tendsto_pow_atTop
    (by decide : (2:ℕ) ≠ 0)))
  filter_upwards with y
  simp only [Function.comp_apply,start,Nat.cast_add,Nat.cast_one]
  exact (Nat.lt_floor_add_one _).le
structure GoodStart (y : ℝ) : Prop where
  big : 2 ≤ y
  lb : 1 ≤ Real.log y
  gap : 3*Real.log y+1 ≤ y/2
  size : 2 ≤ (start y:ℝ)
  small : 1 ≤ Real.log (start y)
  low : y^2 ≤ Real.log (start y)
  cb : OGP.Gain.Pairs.center (start y) ≤ 3*Real.log y
  nn : 0 ≤ OGP.Gain.Pairs.center (start y)
  error : ∀ z : ℂ, ‖z‖ = 1 →
      ‖D z (start y)-1‖ ≤ 260*OGP.Gain.Pairs.center (start y)*‖z-1‖ + 2/Real.log (start y)
lemma good_start : ∀ᶠ y : ℝ in atTop, GoodStart y := by
  have hh := (isLittleO_log_rpow_atTop (r:=1) one_pos).bound (by norm_num : (0:ℝ)<1/12)
  filter_upwards [eventually_ge_atTop (4:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,
    start_top.eventually_ge_atTop 2,start_top.eventually start_d,hh] with y hy hl hs he hg
  have hy' : 2 ≤ y := by linarith
  have hp : 0 < y := by linarith
  obtain ⟨ha,hb⟩ := start_bounds hy'
  have hu : 1 ≤ log (start y) := by nlinarith
  refine ⟨hy',hl,?_,hs,hu,ha,?_,Real.log_nonneg hu,he⟩
  · rw [Real.rpow_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp] at hg
    linarith [le_abs_self (log y)]
  refine (Real.log_le_log (by linarith) hb).trans_eq ?_
  rw [Real.log_pow];norm_num
end GLPrime.Law.Mean
end
end

-- Typical.Removal
section
noncomputable section
open Finset Filter OGP.Gain.Pairs HolShift.Prime
open scoped Real Classical ArithmeticFunction
open Real (log exp)
namespace GLPrime.Law.Mean
variable {z : ℂ} {x y B C : ℝ} {s t q a b m n p d : ℕ}
open ArithmeticFunction (moebius sum_eq_iff_sum_mul_moebius_eq)
lemma mu_norm (d : ℕ) : ‖(moebius d:ℂ)‖ ≤ 1 := by
  rcases ArithmeticFunction.moebius_eq_or d with h|h|h <;> simp [h]
lemma remove_coprime (hq : 0 < q) (n : ℕ) :
    (∑ d ∈ q.divisors.filter (fun d => d ∣ n), (moebius d:ℂ)) =
    if n.Coprime q then (1:ℂ) else 0 := by
  have he : q.divisors.filter (fun d => d ∣ n) = (n.gcd q).divisors := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,hq.ne',
      (Nat.gcd_pos_of_pos_right n hq).ne',ne_eq,not_false_eq_true,and_true]
    exact and_comm
  have hx := (sum_eq_iff_sum_mul_moebius_eq
    (f:=fun j => if j = 1 then (1:ℂ) else 0) (g:=fun _ => (1:ℂ))).mp (by
      intro i hi
      rw [sum_ite_eq',ite_eq_left (Nat.one_mem_divisors.mpr hi.ne')]) _ (Nat.gcd_pos_of_pos_right n hq)
  rw [Nat.sum_divisorsAntidiagonal (fun i _ => (moebius i:ℂ)*1)] at hx
  rw [he]
  simpa only [mul_one,Nat.Coprime] using hx
lemma mu_sum (hq : 0 < q) :
    (∑ d ∈ q.divisors, (moebius d:ℂ)/d) = (q.totient:ℂ)/q := by
  have hx := (sum_eq_iff_sum_mul_moebius_eq (f:=fun n => (n.totient:ℂ))
      (g:=fun n => (n:ℂ))).mp (fun n _ => by exact_mod_cast Nat.sum_totient n) q hq
  rw [Nat.sum_divisorsAntidiagonal (fun i j => (moebius i:ℂ)*(j:ℂ))] at hx
  rw [← hx,sum_div]
  refine sum_congr rfl fun d hd => ?_
  have hv := (Nat.mem_divisors.mp hd).1
  have hp := Nat.pos_of_dvd_of_pos hv hq
  have h₁ : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h₂ : (d:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [Nat.cast_div hv h₂];field_simp
lemma multiples (hd : 0 < d) (x : ℝ) (z : ℂ) :
    (∑ n ∈ (seq x).filter (fun n => d ∣ n), multiplicity z n/n) =
      multiplicity z d/d*A z (x/d) := by
  rw [seq,DM.Mark.sum_multiples hd ⌊x⌋₊ (fun n _ => multiplicity z n/n),
    A,seq,Nat.floor_div_natCast,mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [multiplicity_mul hd (mem_Ioc.mp hm).1,Nat.cast_mul]
  ring
lemma expand (hq : 0 < q) (x : ℝ) (z : ℂ) :
    Aq z x q = ∑ d ∈ q.divisors, ((moebius d:ℂ)/d) * (multiplicity z d*A z (x/d)) := by
  calc
    _ = ∑ n ∈ seq x, ∑ d ∈ q.divisors,
        if d ∣ n then (moebius d:ℂ)*(multiplicity z n/n) else 0 := by
      rw [Aq,sum_filter]
      refine sum_congr rfl fun n _ => ?_
      rw [← sum_filter,← sum_mul,remove_coprime hq,ite_mul,one_mul,zero_mul]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      rw [← sum_filter,← mul_sum,multiples (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hq)]
      ring
end GLPrime.Law.Mean
end
end

-- Typical.Divisor
section
noncomputable section
open Finset Filter OGP.Gain.Pairs HolShift.Prime
open scoped Real Classical ArithmeticFunction
open Real (log exp)
namespace GLPrime.Law.Mean
variable {z : ℂ} {x y B C : ℝ} {s t q a b m n p d : ℕ}
open ArithmeticFunction (moebius)
variable {g M : ℕ}
def cost (M : ℕ) := ∑ d ∈ M.divisors, (1+omega d:ℝ)/d
lemma cost_nn (M : ℕ) : 0 ≤ cost M := by unfold cost;positivity
lemma cost_mono (h : q ∣ M) (hp : 0 < M) : cost q ≤ cost M := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hi).1.trans h,hp.ne'⟩
  intros;positivity
lemma add_omega (hg : 0 < g) (hd : 0 < d) :
    omega (g*d) = omega g + omega d := by
  simp only [omega,(Nat.perm_primeFactorsList_mul hg.ne' hd.ne').length_eq,List.length_append]
lemma weighted (hg : 0 < g) (hq : 0 < q) :
    (∑ d ∈ q.divisors, (omega (g*d):ℝ)/d) ≤ (1+omega g:ℝ)*cost q := by
  rw [cost,mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hq
  rw [add_omega hg hp,Nat.cast_add,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by nlinarith [show 0 ≤ (omega g:ℝ)*omega d by positivity])
    (Nat.cast_nonneg d)
lemma divlog (hx : (d:ℝ) ≤ x) (hd : 0 < d) (hz : ‖z‖ = 1) :
    ‖multiplicity z d*A z (x/d)-A z x‖ ≤
      2*d + ‖z-1‖*‖A z x‖*omega d := by
  have hp : 0 < (d:ℝ) := by positivity
  have hr : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hx' := hp.trans_le hx
  have he := reciprocal_diff hz ((one_le_div hp).mpr hx) (div_le_self hx'.le hr)
  rw [Real.log_div hx'.ne' hp.ne'] at he
  refine (norm_sub_le_norm_sub_add_norm_sub _ (multiplicity z d*A z x) _).trans
    (add_le_add ?_ ?_)
  · rw [← mul_sub,norm_mul,one hz,one_mul,norm_sub_rev]
    linarith only [he,Real.log_le_self hp.le,hr]
  rw [← sub_one_mul,norm_mul,mul_right_comm ‖z-1‖]
  exact mul_le_mul_of_nonneg_right (unit_power hz _) (norm_nonneg _)
lemma local_term (hz : ‖z‖ = 1) (hg : 0 < g) (hd : 0 < d)
    (hx : ((g*d:ℕ):ℝ) ≤ x) :
    ‖((moebius d:ℂ)/d) * (multiplicity z (g*d) * A z (x/(g*d:ℕ))-A z x)‖ ≤
    2*g+‖z-1‖*‖A z x‖*((omega (g*d):ℝ)/d) := by
  rw [norm_mul,norm_div,Complex.norm_natCast]
  have ht := divlog hx (Nat.mul_pos hg hd) hz
  refine (mul_le_mul (div_le_div_of_nonneg_right (mu_norm d) (Nat.cast_nonneg d))
    ht (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [Nat.cast_mul];field_simp
lemma collected (hq : 0 < q) (hg : 0 < g) (z : ℂ) (x : ℝ) :
    multiplicity z g * Aq z (x/g) q - (q.totient:ℂ)/q*A z x =
      ∑ d ∈ q.divisors, ((moebius d:ℂ)/d)*
        (multiplicity z (g*d)*A z (x/(g*d:ℕ))-A z x) := by
  rw [expand hq,← mu_sum hq,mul_sum,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hq
  rw [Nat.cast_mul,show x/g/d = x/((g:ℝ)*d) by field_simp, multiplicity_mul hg hp]
  ring
lemma card_divisors (q : ℕ) : q.divisors.card ≤ q := by
  have hs : q.divisors ⊆ Ioc 0 q := by
    intro d hd
    obtain ⟨hd,hq⟩ := Nat.mem_divisors.mp hd
    exact mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hq),
      Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hd⟩
  simpa using card_le_card hs
lemma reduced_error (hz : ‖z‖ = 1) (hg : 0 < g) (hq : 0 < q) (hx : ((g*q:ℕ):ℝ) ≤ x) :
    ‖multiplicity z g * Aq z (x/g) q - (q.totient:ℂ)/q*A z x‖ ≤
      2*(g:ℝ)*q + ‖z-1‖*‖A z x‖*(1+omega g:ℝ)*cost q := by
  rw [collected hq hg]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (g:=fun d : ℕ => 2*g+‖z-1‖*‖A z x‖*((omega (g*d):ℝ)/d)) fun d hd => ?_).trans ?_)
  · have hv := (Nat.mem_divisors.mp hd).1
    exact local_term hz hg (Nat.pos_of_dvd_of_pos hv hq)
      ((Nat.cast_le.mpr (Nat.mul_le_mul_left g (Nat.le_of_dvd hq hv))).trans hx)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,mul_comm (q.divisors.card:ℝ),
    mul_assoc (‖z-1‖*‖A z x‖)]
  exact add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_divisors q)) (by positivity))
    (mul_le_mul_of_nonneg_left (weighted hg hq) (by positivity))
end GLPrime.Law.Mean
end
end

-- Typical.Descent
section
noncomputable section
open Finset Filter OGP.Gain.Pairs HolShift.Prime
open scoped Real Classical ArithmeticFunction
open Real (log exp)
namespace GLPrime.Law.Mean
variable {z : ℂ} {x y B C : ℝ} {s t q a b m n p d : ℕ}
variable {M g : ℕ}
lemma Fq_bd (hz : ‖z‖ = 1) (hx : 0 ≤ x) (q b : ℕ) :
    ‖Fq z x q b‖ ≤ x := by
  refine (norm_sum_le _ _).trans ?_
  simp only [one hz,sum_const,nsmul_eq_mul,mul_one]
  exact (Nat.cast_le.mpr (card_le_card (show row x q b ⊆ seq x from filter_subset _ _))).trans
    (size hx)
lemma Fq_mul (hg : 0 < g) (q b : ℕ) (z : ℂ) (x : ℝ) :
    Fq z x (g*q) (g*b) = multiplicity z g * Fq z (x/g) q b := by
  have hs : row x (g*q) (g*b) =
      ((seq x).filter (fun n => g ∣ n)).filter fun n => n ≡ g*b [MOD g*q] := by
    ext n
    simp only [row,mem_filter]
    exact ⟨fun h => ⟨⟨h.1,(h.2.dvd_iff (dvd_mul_right g q)).mpr
      (dvd_mul_right g b)⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [Fq,hs,sum_filter,seq,DM.Mark.sum_multiples hg ⌊x⌋₊
    (fun n _ => if n ≡ g*b [MOD g*q] then multiplicity z n else 0),
    Fq,row,seq,Nat.floor_div_natCast,sum_filter,mul_sum]
  refine sum_congr rfl fun n hn => ?_
  simp only [Nat.ModEq.mul_left_cancel_iff' hg.ne',multiplicity_mul hg (mem_Ioc.mp hn).1,
    mul_ite,mul_zero]
def ideal (z : ℂ) (x : ℝ) (g q : ℕ) :=
  z*((x/g/q.totient:ℝ):ℂ)*(multiplicity z g*Aq z (x/g) q)
lemma first_approx (h : LawQ C) (hC : 1 ≤ C) (hz : ‖z‖ = 1)
    (hg : 0 < g) (hq : 0 < q) (hb : b.Coprime q) (hx : ((g*q:ℕ):ℝ) ≤ x) :
    ‖(log x:ℂ)*Fq z x (g*q) (g*b) - ideal z x g q‖ ≤
    (C+1)*((g*q:ℕ):ℝ)^2*x := by
  have hv : (g:ℝ) ≤ (↑(g*q):ℝ) := Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ hq)
  have hm : (q:ℝ) ≤ (↑(g*q):ℝ) := Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ hg)
  have hp : 1 ≤ (g:ℝ) := by exact_mod_cast hg
  have hp' := zero_lt_one.trans_le hp
  have ht := hp'.trans_le (hv.trans hx)
  have hy := (one_le_div hp').mpr (hv.trans hx)
  have hu := div_le_self ht.le hp
  have he := h z hz q b hq hb _ hy
  have h₁ : ‖((log (x/g):ℂ)*Fq z x (g*q) (g*b))-ideal z x g q‖ ≤
      C*((g*q:ℕ):ℝ)^2*x := by
    rw [Fq_mul hg,ideal]
    simp only [Complex.ofReal_div,Complex.ofReal_natCast]
    rw [show (log (x/g):ℂ)*(multiplicity z g*Fq z (x/g) q b) -
      z*(x/g/q.totient:ℂ)*(multiplicity z g*Aq z (x/g) q) =
      multiplicity z g*((log (x/g):ℂ)*Fq z (x/g) q b -
        z*(x/g:ℂ)/q.totient*Aq z (x/g) q) by ring,norm_mul,one hz,one_mul]
    simp only [Complex.ofReal_div,Complex.ofReal_natCast] at he
    have hc := zero_lt_one.trans_le hC
    exact he.trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hm _) hc.le) hu (by positivity) (by positivity))
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (b:=((g*q:ℕ):ℝ)^2*x) ?_ h₁).trans_eq (by ring))
  rw [← sub_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    Real.log_div ht.ne' hp'.ne',sub_sub_cancel,abs_of_nonneg (Real.log_nonneg hp)]
  exact mul_le_mul ((Real.log_le_self hp'.le).trans (hv.trans
    (le_self_pow₀ (hp.trans hv) (by decide)))) (Fq_bd hz ht.le _ _) (norm_nonneg _) (by positivity)
lemma second_approx (hz : ‖z‖ = 1) (hg : 0 < g) (hq : 0 < q)
    (hx : ((g*q:ℕ):ℝ) ≤ x) :
    ‖ideal z x g q - z*x*A z x/(g*q:ℕ)‖ ≤
      2*((g*q:ℕ):ℝ)*x + ‖z-1‖*‖A z x‖*x*cost (g*q)*
        ((1+omega g:ℝ)/g/q.totient) := by
  have hp := Nat.totient_pos.mpr hq
  have ht : 0 < x := (Nat.cast_pos.mpr (Nat.mul_pos hg hq)).trans_le hx
  have h₁ : 1 ≤ (g:ℝ) := by exact_mod_cast hg
  have h₂ : 1 ≤ (q.totient:ℝ) := by exact_mod_cast hp
  have hu := (div_le_self (by positivity : 0 ≤ x/g) h₂).trans (div_le_self ht.le h₁)
  rw [show ideal z x g q - z*x*A z x/(g*q:ℕ) =
      z*((x/g/q.totient:ℝ):ℂ)*(multiplicity z g*Aq z (x/g) q -
        (q.totient:ℂ)/q*A z x) by
          simp only [ideal,Complex.ofReal_div,Complex.ofReal_natCast,Nat.cast_mul]
          have hq' : (q.totient:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
          field_simp,norm_mul,norm_mul,hz,one_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (reduced_error hz hg hq hx) (by positivity)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · rw [Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 2*(g:ℝ)*q)).trans_eq ?_
    ring
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (cost_mono (dvd_mul_left q g) (Nat.mul_pos hg hq)) (by positivity))
      (by positivity : 0 ≤ x/g/q.totient)).trans_eq ?_
  ring
end GLPrime.Law.Mean
end
end

-- Typical.Total
section
noncomputable section
open Finset Filter OGP.Gain.Pairs HolShift.Prime
open scoped Real Classical ArithmeticFunction
open Real (log exp)
namespace GLPrime.Law.Mean
variable {z : ℂ} {x y B C : ℝ} {s t q a b m n p d : ℕ}
variable {M g : ℕ}
def charge (M g : ℕ) := (1+omega g:ℝ)/g/(M/g).totient
def variation (z : ℂ) (x : ℝ) (M : ℕ) :=
  ∑ b ∈ range M, ‖Fq z x M b - F z x/M‖
lemma charge_sum (hM : 0 < M) :
    (∑ b ∈ range M, charge M (M.gcd b)) = cost M := by
  have he (b : ℕ) (_ : b ∈ range M) : M.gcd b ∈ M.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hM.ne'⟩
  rw [← sum_fiberwise_of_maps_to he,cost]
  refine sum_congr rfl fun g hg => ?_
  have hv := (Nat.mem_divisors.mp hg).1
  have hp := Nat.div_pos (Nat.le_of_dvd hM hv) (Nat.pos_of_dvd_of_pos hv hM)
  have ht : ((M/g).totient:ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.totient_pos.mpr hp)).ne'
  rw [sum_congr rfl (g:=fun _ => charge M g) (fun b hb =>
    by rw [(mem_filter.mp hb).2]),sum_const,nsmul_eq_mul,← Nat.totient_div_of_dvd hv,charge]
  field_simp
lemma ordinary_error (h : LawQ C) (hz : ‖z‖ = 1) (_hC : 1 ≤ C)
    (hM : 0 < M) (hx : (M:ℝ) ≤ x) :
    ‖z*x*A z x/M-(log x:ℂ)*(F z x/M)‖ ≤ C*x := by
  have hp : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  rw [← mul_div_assoc,← sub_div,norm_div,Complex.norm_natCast,norm_sub_rev]
  exact (div_le_self (norm_nonneg _) hp).trans (h.unrestricted z hz x (hp.trans hx))
lemma first_total (h : LawQ C) (hC : 1 ≤ C) (hz : ‖z‖ = 1)
    (hg : 0 < g) (hq : 0 < q) (hb : b.Coprime q) (hx : ((g*q:ℕ):ℝ) ≤ x) :
    log x * ‖Fq z x (g*q) (g*b) - F z x/(g*q:ℕ)‖ ≤
      (2*C+3)*((g*q:ℕ):ℝ)^2*x +
        ‖z-1‖*‖A z x‖*x*cost (g*q)*charge (g*q) g := by
  have hp := Nat.mul_pos hg hq
  have hu : 1 ≤ ((g*q:ℕ):ℝ) := by exact_mod_cast hp
  have hv := zero_lt_one.trans_le (hu.trans hx)
  rw [← Real.norm_of_nonneg (Real.log_nonneg (hu.trans hx)),← Complex.norm_real,← norm_mul,
    mul_sub,charge,Nat.mul_div_cancel_left _ hg]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (first_approx h hC hz hg hq hb hx)
      ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add (second_approx hz hg hq hx) (ordinary_error h hz hC hp hx)))).trans ?_)
  have ht := le_self_pow₀ hu (by decide : (2:ℕ) ≠ 0)
  have hc := zero_lt_one.trans_le hC
  linarith only [mul_le_mul_of_nonneg_right ht hv.le,
    mul_le_mul_of_nonneg_right (hu.trans ht) (show 0 ≤ C*x by positivity)]
lemma general_error (h : LawQ C) (hC : 1 ≤ C) (hz : ‖z‖ = 1)
    (hM : 0 < M) (hx : (M:ℝ) ≤ x) (b : ℕ) :
    log x * ‖Fq z x M b - F z x/M‖ ≤ (2*C+3)*(M:ℝ)^2*x +
      ‖z-1‖*‖A z x‖*x*cost M*charge M (M.gcd b) := by
  have hg := Nat.gcd_pos_of_pos_left b hM
  have hv := Nat.gcd_dvd_left M b
  have ht := Nat.coprime_div_gcd_div_gcd (m:=M) (n:=b) hg
  have he := first_total (x:=x) h hC hz hg (Nat.div_pos (Nat.le_of_dvd hM hv) hg)
    ht.symm (by rwa [Nat.mul_div_cancel' hv])
  rwa [Nat.mul_div_cancel' hv,Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)] at he
lemma total_error (h : LawQ C) (hC : 1 ≤ C) (hz : ‖z‖ = 1)
    (hM : 0 < M) (hx : (M:ℝ) ≤ x) :
    log x * variation z x M ≤
      (2*C+3)*(M:ℝ)^3*x + ‖z-1‖*‖A z x‖*x*cost M^2 := by
  rw [variation,mul_sum]
  refine (sum_le_sum (s:=range M) fun b _ => general_error h hC hz hM hx b).trans_eq ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,← mul_sum,charge_sum hM]
  ring
lemma scale_a (h : Law1 C) (hz : ‖z‖ = 1) (hx : 1 ≤ x) (hl : 0 < log x) :
    ‖A z x‖/log x ≤ ‖U z x‖+C/log x := by
  have hp := zero_lt_one.trans_le hx
  have he : ‖U z x-z*(A z x/(log x:ℂ))‖ ≤ C/log x := by
    have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have hl' : (log x:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    rw [show U z x-z*(A z x/(log x:ℂ)) =
        ((log x:ℂ)*F z x-z*x*A z x)/x/(log x:ℂ) by rw [U];field_simp,
      norm_div,norm_div,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg hp.le,Real.norm_of_nonneg hl.le]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hp).mpr (h z hz x hx)) hl.le
  have hv := norm_le_norm_add_norm_sub (U z x) (z*(A z x/(log x:ℂ)))
  rw [norm_mul,hz,one_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg hl.le] at hv
  exact hv.trans (add_le_add le_rfl he)
theorem normalized_error (h : LawQ C) (hC : 1 ≤ C) (hz : ‖z‖ = 1)
    (hM : 0 < M) (hx : (M:ℝ) ≤ x) (hl : 0 < log x) :
    variation z x M ≤
      x*((2*C+3)*(M:ℝ)^3/log x + cost M^2 * ‖z-1‖ * (‖U z x‖+C/log x)) := by
  have hp := (Nat.cast_pos.mpr hM).trans_le hx
  have hu : 1 ≤ x := le_trans (by exact_mod_cast hM : 1 ≤ (M:ℝ)) hx
  refine ((le_div_iff₀ hl).mpr ((mul_comm _ _).le.trans (total_error h hC hz hM hx))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (scale_a h.unrestricted hz hu hl) (by positivity))) hp.le)
  ring
end GLPrime.Law.Mean
end
end

-- Typical.Poisson
section
noncomputable section
open Finset Filter OGP.Gain.Pairs HolShift.Prime
open scoped Real Classical ArithmeticFunction
open Real (log exp)
namespace GLPrime.Law.Mean
variable {z : ℂ} {x y B C : ℝ} {s t q a b m n p d : ℕ}
lemma GoodStart.positive (h : GoodStart y) : 0 < y := by linarith [h.big]
lemma GoodStart.interval (h : GoodStart y) (hn : |center n-y| ≤ 1) :
    y/2 ≤ center n-center (start y) ∧
    |center n-center (start y)-y| ≤ 1+3*log y := by
  obtain ⟨ha,hb⟩ := abs_le.mp hn
  refine ⟨by linarith [h.gap,h.cb],abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [h.cb,ha]
  linarith only [h.nn,h.lb,hb]
lemma GoodStart.ordered (h : GoodStart y) (hn : |center n-y| ≤ 1) (hl : 0 < log n) :
    start y ≤ n := by
  have ht : center (start y) ≤ center n := by linarith [(h.interval hn).1,h.big]
  have ha := (Real.log_le_log_iff (zero_lt_one.trans_le h.small) hl).mp ht
  have hh : 0 < (start y:ℝ) := by linarith [h.size]
  have hb : 0 < (n:ℝ) := hl.trans_le (Real.log_le_self (Nat.cast_nonneg n))
  exact Nat.cast_le.mp ((Real.log_le_log_iff hh hb).mp ha)
lemma GoodStart.accum (h : GoodStart y) (hz : ‖z‖ = 1)
    (hn : |center n-y| ≤ 1) :
    ‖z*(poisson (center n-center (start y)) z * D z (start y)) - poisson y z‖ ≤
    800*log y*(‖z-1‖*damp (y/2) z)+2/log (start y) := by
  obtain ⟨ha,hb⟩ := h.interval hn
  have hw := h.positive
  have he := damp_nn (y/2) z
  have ht := damp_one hz (show 0 ≤ y/2 by positivity)
  refine (initial_error hz hw.le ha (start y)).trans ?_
  have hl := zero_lt_one.trans_le h.small
  have h₁ : 260*center (start y) + (1+2*|center n-center (start y)-y|) ≤
      800*log y := by linarith only [h.cb,h.lb,hb]
  have h₂ := mul_le_mul_of_nonneg_left (h.error z hz) he
  linarith only [h₂,mul_le_mul_of_nonneg_right h₁ (mul_nonneg (norm_nonneg (z-1)) he),
    mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 2/log (start y))]
lemma GoodStart.mean (h : GoodStart y) (h₁ : Law1 C) (hC : 1 ≤ C) (hz : ‖z‖ = 1)
    (hn : |center n-y| ≤ 1) (hl : 0 < log n) :
    ‖U z n - poisson y z‖ ≤ (C+800)*log y*budget y z := by
  have he := approach h₁ hC hz h.size h.small (h.ordered hn hl)
  have hp := h.positive
  have hℓ := h.lb
  have hc' := zero_lt_one.trans_le hC
  have ha : y ≤ log (start y) := (le_self_pow₀ (show 1 ≤ y by linarith [h.big])
    (by decide : (2:ℕ) ≠ 0)).trans h.low
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add he (h.accum hz hn)).trans ?_)
  rw [budget,mul_add]
  have hb : 800*log y*(‖z-1‖*damp (y/2) z) ≤ (C+800)*log y*(‖z-1‖*damp (y/2) z) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (zero_le_one.trans hℓ)) (mul_nonneg (norm_nonneg _) (damp_nn _ _))
  have ht : (C+45)/log (start y) ≤ (C+800)*log y*(1/y) := by
    rw [← mul_div_assoc,mul_one]
    have hh := mul_le_mul_of_nonneg_left hℓ (by positivity : 0 ≤ C+800)
    exact div_le_div₀ (by positivity) (by linarith) hp ha
  simp only [div_eq_mul_inv] at ht hb ⊢
  linarith only [ht,hb]
theorem ordinary :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ y : ℝ in atTop, ∀ n : ℕ, |center n-y| ≤ 1 → 0 < log n →
      ∀ z : ℂ, ‖z‖ = 1 → ‖U z n - poisson y z‖ ≤ C*log y*budget y z := by
  obtain ⟨C,hC,h⟩ := log_law
  refine ⟨C+800,by linarith,?_⟩
  filter_upwards [good_start] with y hy n hn hl z hz
  exact hy.mean h.unrestricted hC hz hn hl
lemma midrange (hx : 2 ≤ x) (hn : √x ≤ n) (hn' : (n:ℝ) ≤ 2*x) :
    |center n-center x| ≤ 1 ∧ 0 < log n := by
  have hp : 0 < x := by linarith
  have hL := Real.log_pos (by linarith : 1 < x)
  have hv := Real.log_le_log (Real.sqrt_pos.mpr hp) hn
  rw [Real.log_sqrt hp.le] at hv
  have hℓ : 0 < log n := by linarith
  refine ⟨?_,hℓ⟩
  have ha := Real.log_le_log (by positivity : 0 < log x/2) hv
  rw [Real.log_div hL.ne' (by norm_num)] at ha
  have hb := Real.log_le_log ((Real.sqrt_pos.mpr hp).trans_le hn) hn'
  rw [Real.log_mul (by norm_num) hp.ne'] at hb
  have hc := Real.log_le_log hℓ (by linarith [Real.log_le_log (by norm_num) hx] :
    log n ≤ 2*log x)
  rw [Real.log_mul (by norm_num) hL.ne'] at hc
  unfold center
  exact abs_le.mpr ⟨by linarith [Real.log_two_lt_d9],by linarith [Real.log_two_lt_d9]⟩
end GLPrime.Law.Mean
end
end

-- Typical.Period
section
noncomputable section
open Finset Filter OGP.Gain.Pairs OGP.Model GLPrime.Law.Mean
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law.SieveWeight
variable {z : ℂ} {X x y B C : ℝ} {M N n q a b p d H : ℕ}
def cutoff (y : ℝ) := y^(23/24:ℝ)
def period (y : ℝ) := ∏ p ∈ primes (cutoff y), p
def height (M : ℕ) := (M:ℝ)/M.totient
def loss (y : ℝ) := y^(1/20:ℝ)
def weight (M n : ℕ) : ℂ := if n.Coprime M then (height M:ℂ) else 0
lemma cutoff_pos (hy : 0 < y) : 0 < cutoff y := by unfold cutoff;positivity
lemma period_pos (y : ℝ) : 0 < period y :=
  prod_pos fun p hp => (primeSet_primes _ p hp).pos
lemma support (y : ℝ) : (period y).primeFactors = primes (cutoff y) :=
  Nat.primeFactors_prod (primeSet_primes _)
lemma height_nn (M : ℕ) : 0 ≤ height M := by unfold height;positivity
lemma weight_le (M n : ℕ) : ‖weight M n‖ ≤ height M := by
  unfold weight
  split
  · rw [Complex.norm_real,Real.norm_of_nonneg (height_nn _)]
  rw [norm_zero];exact height_nn _
lemma height_product (hm : 0 < M) :
    height M = ∏ p ∈ M.primeFactors, (1-(p:ℝ)⁻¹)⁻¹ := by
  have he := congrArg (fun r : ℚ => (r:ℝ)) (Nat.totient_eq_mul_prod_factors M)
  push_cast at he
  rw [height,he,prod_inv_distrib]
  simp only [div_eq_mul_inv,mul_inv,← mul_assoc,mul_inv_cancel₀ (show (M:ℝ) ≠ 0 by positivity),one_mul]
lemma height_prime (hp : p.Prime) : (1-(p:ℝ)⁻¹)⁻¹ ≤ exp (2/p) := by
  have ht := Trunc.p_large hp
  have hv : 0 < (p:ℝ) := by linarith
  have he : (p:ℝ)⁻¹ ≤ 1/2 := by rw [inv_le_iff_one_le_mul₀ hv];linarith
  have ha : 0 < 1-(p:ℝ)⁻¹ := by linarith
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [inv_le_iff_one_le_mul₀ ha]
  field_simp
  linarith
lemma height_bound (y : ℝ) :
    height (period y) ≤ exp (2*unionMass plain (primes (cutoff y))) := by
  rw [height_product (period_pos y),support]
  have he (p : ℕ) (hp : p ∈ primes (cutoff y)) : 0 ≤ (1-(p:ℝ)⁻¹)⁻¹ :=
    inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀
      (by exact_mod_cast (primeSet_primes _ p hp).one_le)))
  refine (prod_le_prod₀ he (fun p hp => height_prime (primeSet_primes _ p hp))).trans_eq ?_
  rw [unionMass,mul_sum,Real.exp_sum]
  simp [plain,div_eq_mul_inv]
lemma cost_bound (y : ℝ) :
    Mean.cost (period y) ≤ 5 * exp (16*unionMass plain (primes (cutoff y))) := by
  have ht : ∀ d ∈ (period y).divisors, smooth (primes (cutoff y)) d := by
    intro d hd
    have hv := (Nat.mem_divisors.mp hd).1
    rw [smooth,← support]
    exact ⟨Nat.pos_of_dvd_of_pos hv (period_pos y),Nat.primeFactors_mono hv (period_pos y).ne'⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tilt_sum (primeSet_primes _) ht) (by norm_num))
  rw [Mean.cost,mul_sum]
  refine sum_le_sum fun d _ => ?_
  have he := omega_point (omega d) 0
  simp only [mul_zero,neg_zero,Real.exp_zero,mul_one,zero_add] at he
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  linarith only [he,one_le_pow₀ (n:=omega d) Trunc.tilt_big.le]
lemma loss_top : Tendsto loss atTop atTop := tendsto_rpow_atTop (by norm_num)
lemma cutoff_top : Tendsto cutoff atTop atTop := tendsto_rpow_atTop (by norm_num)
lemma loss_bounds :
    ∀ᶠ y : ℝ in atTop, height (period y) ≤ loss y ∧ Mean.cost (period y) ≤ loss y := by
  obtain ⟨C,_,h⟩ := plain_mertens
  filter_upwards [cutoff_top.eventually h,OGP.Gain.Pairs.center_top.eventually_ge_atTop C,
    OGP.Gain.Pairs.center_top.eventually_ge_atTop 0,
    Real.tendsto_log_atTop.eventually_ge_atTop 5,eventually_gt_atTop (1:ℝ),
    log_power_small (by norm_num : (0:ℝ)<1/20) 33] with y hu hc ht hl hy he
  have hl' := Real.log_pos hy
  have hb : unionMass plain (primes (cutoff y)) ≤ 2*center y := by
    have hh : center (cutoff y) ≤ center y := by
      unfold center cutoff
      rw [Real.log_rpow (by linarith)]
      exact Real.log_le_log (by positivity) (by linarith)
    linarith [(abs_le.mp hu).2]
  have hw : exp (32*center y) = log y ^ (32:ℕ) := by
    rw [center,show (32:ℝ)=↑(32:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hl']
  have h₁ := Real.exp_le_exp.mpr (by linarith : 16*unionMass plain (primes (cutoff y)) ≤ 32*center y)
  have h₂ := Real.exp_le_exp.mpr (by linarith : 2*unionMass plain (primes (cutoff y)) ≤ 32*center y)
  rw [hw] at h₁ h₂
  rw [pow_succ,mul_comm] at he
  refine ⟨(height_bound y).trans (h₂.trans ?_), (cost_bound y).trans ?_⟩
  · exact (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ log y)).trans he
  exact (mul_le_mul hl h₁ (by positivity) hl'.le).trans he
end GLPrime.Law.SieveWeight
end
end

-- Typical.Ramanujan
section
noncomputable section
open Finset Filter OGP.Gain.Pairs OGP.Model GLPrime.Law.Mean
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law.SieveWeight
variable {z : ℂ} {X x y B C : ℝ} {M N n q a b p d H : ℕ}
open OGP.Grid GLPrime.Circle
open ArithmeticFunction (moebius)
variable {α : ℝ}
def denom (α : ℝ) := orderOf (tone 1 α)
def reduced (M : ℕ) (α : ℝ) :=
  ∑ n ∈ (range M).filter (fun n => n.Coprime M), tone n α
def avg (M : ℕ) (α : ℝ) := reduced M α / (M.totient:ℂ)
lemma tone_one : tone n α = 1 ↔ denom α ∣ n := by
  rw [denom,orderOf_dvd_iff_pow_eq_one,tone_pow]
lemma divides (hq : 0 < q) (a : ℤ) : denom (a/q) ∣ q := by
  apply tone_one.mp
  rw [← mul_one q,← tone_mul,mul_one,mul_div_cancel₀ _ (by positivity : (q:ℝ) ≠ 0)]
  simpa [tone] using tone_shift 1 0 a
lemma periodic (hd : denom α ∣ M) (n : ℕ) : tone n α = tone (n % M) α := by
  have he : tone (M*(n/M)) α = 1 := tone_one.mpr (hd.trans (dvd_mul_right _ _))
  calc
    _ = tone (n % M+M*(n/M)) α := by rw [Nat.mod_add_div]
    _ = _ := by rw [tone_plus,he,mul_one]
lemma multiples_range (hd : 0 < d) (he : d ∣ q) (f : ℕ → ℂ) :
    (∑ n ∈ (range q).filter (fun n => d ∣ n), f n) =
      ∑ j ∈ range (q/d), f (d*j) := by
  refine sum_nbij' (fun n => n/d) (fun j => d*j) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn,hv⟩ := mem_filter.mp hn
    rw [mem_range,← Nat.mul_lt_mul_left hd,Nat.mul_div_cancel' hv,Nat.mul_div_cancel' he]
    exact mem_range.mp hn
  · intro j hj
    refine mem_filter.mpr ⟨mem_range.mpr ?_,dvd_mul_right _ _⟩
    exact ((Nat.mul_lt_mul_left hd).mpr (mem_range.mp hj)).trans_eq (Nat.mul_div_cancel' he)
  · intro n hn;exact Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intro j _;exact Nat.mul_div_cancel_left j hd
  intro n hn;rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]
lemma multiples_character (hq : 0 < q) (hr : denom α = q) (hd : d ∣ q) :
    (∑ n ∈ (range q).filter (fun n => d ∣ n), tone n α) =
      if d = q then 1 else 0 := by
  rw [multiples_range (Nat.pos_of_dvd_of_pos hd hq) hd]
  split
  next h =>
    subst d
    rw [Nat.div_self hq,sum_range_one,mul_zero,← tone_pow,pow_zero]
  next h =>
    have ht : tone d α ≠ 1 := fun he => h (Nat.dvd_antisymm hd (hr ▸ tone_one.mp he))
    have he (j : ℕ) : tone (d*j) α = tone d α ^ j := by
      rw [← tone_pow α (d*j),← tone_pow α d,← pow_mul]
    simp_rw [he]
    apply mul_right_cancel₀ (sub_ne_zero.mpr ht)
    rw [geom_sum_mul,← he,Nat.mul_div_cancel' hd,tone_one.mpr hr.dvd,sub_self,zero_mul]
lemma primitive (hq : 0 < q) (hr : denom α = q) : reduced q α = (moebius q:ℂ) := by
  calc
    _ = ∑ n ∈ range q, ∑ d ∈ q.divisors,
        if d ∣ n then (moebius d:ℂ)*tone n α else 0 := by
      rw [reduced,sum_filter]
      refine sum_congr rfl fun n _ => ?_
      rw [← sum_filter,← sum_mul,remove_coprime hq,ite_mul,one_mul,zero_mul]
    _ = ∑ d ∈ q.divisors, if d = q then (moebius d:ℂ) else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      rw [← sum_filter,← mul_sum,multiples_character hq hr (Nat.mem_divisors.mp hd).1,
        mul_ite,mul_one,mul_zero]
    _ = _ := by rw [sum_ite_eq',ite_eq_left (Nat.mem_divisors.mpr ⟨dvd_refl q,hq.ne'⟩)]
lemma prime_missing (hs : Squarefree q) (hy : 0 < y) (h : ¬q ∣ period y) :
    cutoff y/2 ≤ (q.totient:ℝ) := by
  have hu : ¬ q.primeFactors ⊆ primes (cutoff y) := by
    intro he
    have ht := prod_dvd_prod_of_subset _ _ (fun p => p) he
    rw [Nat.prod_primeFactors_of_squarefree hs] at ht
    exact h ht
  obtain ⟨p,hp,hb⟩ := not_subset.mp hu
  obtain ⟨hr,hd,hq⟩ := Nat.mem_primeFactors.mp hp
  have ha : cutoff y < p := lt_of_not_ge (fun hv =>
    hb ((mem_primes (cutoff_pos hy).le).mpr ⟨hr,hv⟩))
  have ht := Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq))
    (Nat.totient_dvd_of_dvd hd)
  have ht' := Nat.cast_le (α:=ℝ) |>.mpr ht
  rw [Nat.totient_prime hr,Nat.cast_sub hr.one_le,Nat.cast_one] at ht'
  linarith [Trunc.p_large hr]
lemma avg_bound (hy : 0 < y) (hq : 0 < q) (hr : denom α = q) (h : ¬q ∣ period y) :
    ‖avg q α‖ ≤ 2/cutoff y := by
  have hc := cutoff_pos hy
  rw [avg,primitive hq hr,norm_div,Complex.norm_natCast]
  by_cases he : moebius q = 0
  · rw [he,Int.cast_zero,norm_zero,zero_div]; positivity
  have ht := prime_missing (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp he) hy h
  refine (div_le_div₀ zero_le_one (mu_norm q) (by positivity : 0 < cutoff y / 2) ht).trans_eq ?_
  ring
end GLPrime.Law.SieveWeight
end
end

-- Typical.Scale
section
noncomputable section
open Finset Filter OGP.Gain.Pairs OGP.Model GLPrime.Law.Mean
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law.SieveWeight
variable {z : ℂ} {X x y B C : ℝ} {M N n q a b p d H : ℕ}
lemma card_primes (hx : 0 ≤ x) : ((primes x).card:ℝ) ≤ x := by
  apply le_trans _ (size hx)
  apply Nat.cast_le.mpr
  refine card_le_card fun p hp => ?_
  obtain ⟨ha,hb⟩ := (mem_primes hx).mp hp
  exact (mem_seq hx).mpr ⟨ha.pos,hb⟩
lemma log_primorial (hy : 1 ≤ y) :
    log (period y) ≤ cutoff y * log y := by
  have hp := zero_lt_one.trans_le hy
  have hc := cutoff_pos hp
  have hk : cutoff y ≤ y :=
    Real.rpow_le_self_of_one_le hy (by norm_num)
  rw [period,Nat.cast_prod,Real.log_prod (fun (p:ℕ) h => (Nat.cast_ne_zero.mpr
    (primeSet_primes _ p h).ne_zero : (p:ℝ) ≠ 0))]
  refine (sum_le_card_nsmul _ _ (log y) ?_).trans ?_
  · intro p ha
    obtain ⟨ht,he⟩ := (mem_primes hc.le).mp ha
    exact Real.log_le_log (Nat.cast_pos.mpr ht.pos) (he.trans hk)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_primes hc.le) (Real.log_nonneg hy)
lemma period_size :
    ∀ᶠ X : ℝ in atTop, (period (center X):ℝ)^6 ≤ log X := by
  have he := (isLittleO_log_rpow_atTop (r:=1/24)
    (by norm_num : (0:ℝ)<1/24)).bound (by norm_num : (0:ℝ)<1/6)
  filter_upwards [OGP.Gain.Pairs.center_top.eventually he,
    OGP.Gain.Pairs.center_top.eventually_ge_atTop 1,Real.tendsto_log_atTop.eventually_gt_atTop 0]
    with X h hy hl
  have hp := zero_lt_one.trans_le hy
  have hm := period_pos (center X)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity :
    0 < center X^(1/24:ℝ))] at h
  have ht : log (center X) ≤ 1/6*center X^(1/24:ℝ) := (le_abs_self _).trans h
  apply (Real.log_le_log_iff (by positivity) hl).mp
  rw [Real.log_pow]
  norm_num
  have hw : cutoff (center X)*center X^(1/24:ℝ) = center X := by
    rw [cutoff,← Real.rpow_add hp];norm_num
  exact (mul_le_mul_of_nonneg_left ((log_primorial hy).trans
    (mul_le_mul_of_nonneg_left ht (cutoff_pos hp).le))
    (by norm_num : (0:ℝ) ≤ 6)).trans (by unfold center at *; linarith only [hw])
structure Sized (X : ℝ) : Prop where
  big : 2 ≤ X
  base : 2 ≤ center X
  log_big : 2 ≤ log X
  mod_small : (period (center X):ℝ)^6 ≤ log X
  mod_lt : (period (center X):ℝ) ≤ √X
  room : (2*center X)^2 ≤ log X
  heights : height (period (center X)) ≤ loss (center X)
  costs : Mean.cost (period (center X)) ≤ loss (center X)
  logs : log (center X) ≤ loss (center X)
lemma sized : ∀ᶠ X : ℝ in atTop, Sized X := by
  filter_upwards [eventually_ge_atTop (2:ℝ),OGP.Gain.Pairs.center_top.eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually_ge_atTop 2,period_size,below_log 4,
    OGP.Gain.Pairs.center_top.eventually loss_bounds,
    OGP.Gain.Pairs.center_top.eventually (log_power_small (by norm_num : (0:ℝ)<1/20) 1)]
    with X hx hy hl hm ht he hg
  rw [pow_one] at hg
  refine ⟨hx,hy,hl,hm,?_,?_,he.1,he.2,hg⟩
  · have hv : 1 ≤ (period (center X):ℝ) := by exact_mod_cast period_pos (center X)
    apply (Real.le_sqrt (by positivity) (by linarith)).mpr
    exact (pow_le_pow_right₀ hv (by decide : 2 ≤ 6)).trans
      (hm.trans (Real.log_le_self (by linarith)))
  apply le_trans _ ht
  have hw : 4 ≤ (center X)^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg (center X))]
lemma loss_ge (hy : 1 ≤ y) : 1 ≤ loss y := Real.one_le_rpow hy (by norm_num)
lemma Sized.positive (h : Sized X) : 0 < center X := by linarith [h.base]
lemma Sized.pos (h : Sized X) : 0 < X := by linarith [h.big]
lemma Sized.loss (h : Sized X) : 1 ≤ SieveWeight.loss (center X) := loss_ge (by linarith [h.base])
lemma Sized.prefixSize (h : Sized X) (hn : √X ≤ n) :
    (period (center X):ℝ)^3*center X ≤ log n := by
  have hp := h.pos
  have hy := h.positive
  have he := Real.log_le_log (Real.sqrt_pos.mpr hp) hn
  rw [Real.log_sqrt hp.le] at he
  refine le_trans ?_ he
  have hu := mul_le_mul h.mod_small h.room (sq_nonneg _) (by linarith [h.log_big])
  apply le_of_sq_le_sq _ (by linarith [h.log_big] : 0 ≤ log X/2)
  linarith only [hu]
end GLPrime.Law.SieveWeight
end
end

-- Typical.Normalize
section
noncomputable section
open Finset Filter OGP.Gain.Pairs OGP.Model GLPrime.Law.Mean
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law.SieveWeight
variable {z : ℂ} {X x y B C : ℝ} {M N n q a b p d H : ℕ}
variable {R L : ℝ}
lemma budget_ge (y : ℝ) (z : ℂ) : 1/y ≤ budget y z :=
  le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) (damp_nn _ _))
lemma small_fraction (hR : 1 ≤ R) (hy : 0 < y) (hB : 0 ≤ B) (hC : C ≤ R)
    (hl : 0 < L) (h : B*y ≤ L) (z : ℂ) :
    C*B/L ≤ R*budget y z := by
  have hr := zero_lt_one.trans_le hR
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (budget_ge y z) hr.le)
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ hl hy,mul_assoc]
  exact mul_le_mul hC h (by positivity) hr.le
lemma budget_unit (hz : ‖z‖ = 1) (hy : 0 < y) (hR : 1 ≤ R) {w : ℂ}
    (h : ‖w-poisson y z‖ ≤ R^2 * budget y z) :
    ‖z-1‖ * (‖w‖ + R * budget y z) ≤ 5 * R^2 * budget y z := by
  have he := norm_le_norm_add_norm_sub (poisson y z) w
  rw [bernorm,norm_sub_rev] at he
  have hd := damp_mono hz (by linarith : y/2 ≤ y)
  have hv := budget_nn hy.le z
  have hr := zero_lt_one.trans_le hR
  have hu : ‖w‖ + R*budget y z ≤ damp (y/2) z + 2*R^2*budget y z := by
    linarith only [he,hd,h,mul_le_mul_of_nonneg_right
      (le_self_pow₀ hR (by decide : (2:ℕ) ≠ 0)) hv]
  refine (mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans ?_
  have ht := mul_le_mul_of_nonneg_right (Trunc.unit_bound hz)
    (by positivity : 0 ≤ R^2*budget y z)
  have hc := le_mul_of_one_le_left hv (one_le_pow₀ (n:=2) hR)
  have hx : ‖z-1‖*damp (y/2) z ≤ budget y z := le_add_of_nonneg_right (by positivity)
  linarith only [ht,hc,hx]
lemma price (hs : Sized X) (h : LawQ C) (hC : 1 ≤ C) (hc : 2*C+3 ≤ loss (center X))
    (hn : √X ≤ n) (hl : 0 < log n) (hz : ‖z‖ = 1)
    (he : ‖Mean.U z n-poisson (center X) z‖ ≤ loss (center X)^2*budget (center X) z) :
    variation z n (period (center X)) ≤
      (n:ℝ)*(6*loss (center X)^4*budget (center X) z) := by
  let y := center X
  let R := loss y
  let D := period y
  have hR : 1 ≤ R := hs.loss
  have hd : 1 ≤ (D:ℝ)^3 := one_le_pow₀ (by exact_mod_cast period_pos y)
  have hh : y ≤ log n := (le_mul_of_one_le_left hs.positive.le hd).trans (hs.prefixSize hn)
  have ht := small_fraction hR hs.positive (by positivity) hc hl (hs.prefixSize hn) z
  have hu : C/log n ≤ R*budget y z := by
    have hw := small_fraction hR hs.positive zero_le_one (show C ≤ loss (center X) by linarith)
      hl ((one_mul y).le.trans hh) z
    simpa only [mul_one] using hw
  have hv := (mul_le_mul_of_nonneg_left (add_le_add le_rfl hu)
    (norm_nonneg (z-1))).trans (budget_unit hz hs.positive hR he)
  have hm := Mean.cost_nn D
  have hp := (hs.mod_lt.trans hn)
  have hb := budget_nn hs.positive.le z
  have hk := zero_lt_one.trans_le hR
  refine (normalized_error h hC hz (period_pos _) hp hl).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [mul_assoc (Mean.cost _ ^ 2)]
  refine (add_le_add ht (mul_le_mul (pow_le_pow_left₀ hm hs.costs 2)
    hv (mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _)
      (div_nonneg (zero_le_one.trans hC) hl.le))) (sq_nonneg _))).trans ?_
  have hx := mul_le_mul_of_nonneg_right (le_self_pow₀ hR (by decide : (4:ℕ) ≠ 0)) hb
  dsimp [R,y] at *
  linarith only [hx]
def Close (X : ℝ) : Prop :=
  ∀ n : ℕ, √X ≤ n → (n:ℝ) ≤ 2*X → ∀ z : ℂ, ‖z‖ = 1 →
    ‖Mean.U z n - poisson (center X) z‖ ≤ loss (center X)^2*budget (center X) z ∧
    variation z n (period (center X)) ≤ (n:ℝ)*(6*loss (center X)^4*budget (center X) z)
lemma close : ∀ᶠ X : ℝ in atTop, Close X := by
  obtain ⟨C,hC,h⟩ := log_law
  obtain ⟨B,hB,hu⟩ := ordinary
  filter_upwards [sized,OGP.Gain.Pairs.center_top.eventually hu,
    (loss_top.comp OGP.Gain.Pairs.center_top).eventually_ge_atTop (2*C+3),
    (loss_top.comp OGP.Gain.Pairs.center_top).eventually_ge_atTop B]
    with X hs hw hc hb n hn hn' z hz
  have hy := hs.positive
  obtain ⟨hm,hl⟩ := midrange hs.big hn hn'
  have ht := hw n hm hl z hz
  have ha : ‖Mean.U z n-poisson (center X) z‖ ≤ loss (center X)^2*budget (center X) z := by
    rw [sq]
    exact ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul hb hs.logs
      (Real.log_nonneg (by linarith [hs.base])) (zero_le_one.trans hs.loss)) (budget_nn hy.le z))
  exact ⟨ha,price hs h hC hc hn hl hz ha⟩
end GLPrime.Law.SieveWeight
end
end

-- Typical.Prefix
section
noncomputable section
open Finset Filter OGP.Gain.Pairs OGP.Model GLPrime.Law.Mean
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law.SieveWeight
variable {z : ℂ} {X x y B C : ℝ} {M N n q a b p d H : ℕ}
variable {k h t : ℕ}
def unshift (M h : ℕ) := M - h % M
def pref (z : ℂ) (n M k : ℕ) :=
  ∑ m ∈ seq n, weight M (m+k)*multiplicity z m
def residues (M k : ℕ) := (range M).filter fun b => (b+k).Coprime M
lemma weight_congr (he : a ≡ b [MOD M]) : weight M a = weight M b := by
  simp only [weight,Nat.Coprime,he.gcd_eq]
lemma weight_undo (hM : 0 < M) (n h : ℕ) :
    weight M (n+h+unshift M h) = weight M n := by
  apply weight_congr
  have he : h+unshift M h ≡ 0 [MOD M] := by
    unfold unshift
    have hc : h ≡ h % M [MOD M] := (Nat.mod_mod h M).symm
    refine (hc.add_right _).trans ?_
    rw [Nat.add_sub_of_le (Nat.mod_lt h hM).le]
    simp [Nat.ModEq]
  rw [add_assoc]
  simpa only [add_zero] using he.add_left n
lemma residues_card (M k : ℕ) : (residues M k).card = M.totient := by
  rw [← Nat.filter_coprime_Ico_eq_totient M k]
  refine card_bij (fun b _ => b+k) ?_ ?_ ?_
  · intro b hb
    obtain ⟨hb,hc⟩ := mem_filter.mp hb
    have ht := mem_range.mp hb
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hc.symm⟩
  · intros;omega
  intro r hr
  obtain ⟨hr,hc⟩ := mem_filter.mp hr
  obtain ⟨ha,hb⟩ := mem_Ico.mp hr
  refine ⟨r-k,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩
  rw [Nat.sub_add_cancel ha];exact hc.symm
lemma prefix_eq (hM : 0 < M) (n k : ℕ) (z : ℂ) :
    pref z n M k = (height M:ℂ)*∑ b ∈ residues M k, Fq z n M b := by
  have he : ∀ m ∈ seq n, m % M ∈ range M := fun m _ => mem_range.mpr (Nat.mod_lt m hM)
  rw [pref,← sum_fiberwise_of_maps_to he,residues,sum_filter,mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have hv : (seq n).filter (fun m => m % M=b) = row n M b :=
    filter_congr fun _ _ => (reduce_iff (mem_range.mp hb)).symm
  rw [hv]
  calc
    _ = ∑ m ∈ row n M b, weight M (b+k)*multiplicity z m := by
      refine sum_congr rfl fun m hm => ?_
      rw [weight_congr (((mem_filter.mp hm).2 : m ≡ b [MOD M]).add_right k)]
    _ = _ := by rw [← mul_sum,weight,Fq];split <;> simp
lemma prefix_close (hM : 0 < M) (n k : ℕ) (z : ℂ) :
    ‖pref z n M k - F z n‖ ≤ height M * variation z n M := by
  have hp := Nat.totient_pos.mpr hM
  have hm : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have ht : (M.totient:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have he : (height M:ℂ)*(∑ _ ∈ residues M k, F z n/M) = F z n := by
    rw [sum_const,nsmul_eq_mul,residues_card,height,Complex.ofReal_div,Complex.ofReal_natCast,
      Complex.ofReal_natCast]
    field_simp
  rw [prefix_eq hM,← he,← mul_sub,← sum_sub_distrib,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (height_nn _)]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => norm_nonneg _)) (height_nn _)
lemma prefix_bound (hs : Sized X) (hc : Close X) (hn : √X ≤ n) (hn' : (n:ℝ) ≤ 2*X)
    (hz : ‖z‖ = 1) (k : ℕ) :
    ‖pref z n (period (center X)) k - (n:ℂ)*poisson (center X) z‖ ≤
      (n:ℝ)*(7*loss (center X)^5*budget (center X) z) := by
  obtain ⟨hu,hv⟩ := hc n hn hn' z hz
  have hn₀ := Nat.cast_pos.mp ((Real.sqrt_pos.mpr hs.pos).trans_le hn)
  have he : (n:ℂ) ≠ 0 := by exact_mod_cast hn₀.ne'
  have ht : ‖F z n - (n:ℂ)*poisson (center X) z‖ ≤
      (n:ℝ)*(loss (center X)^2*budget (center X) z) := by
    rw [show F z n - (n:ℂ)*poisson (center X) z = (n:ℂ)*
      (Mean.U z n-poisson (center X) z) by
        rw [Mean.U,Complex.ofReal_natCast];field_simp,norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)
  have hr := hs.loss
  have hp := zero_lt_one.trans_le hr
  have hb := budget_nn hs.positive.le z
  have hv' := (prefix_close (period_pos (center X)) n k z).trans
    (mul_le_mul hs.heights hv (by unfold variation;positivity) hp.le)
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hv' ht).trans ?_)
  have hh := pow_le_pow_right₀ hr (show 2 ≤ 5 by decide)
  linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg (Nat.cast_nonneg n) hb)]
end GLPrime.Law.SieveWeight
end
end

-- Typical.Cycle
section
noncomputable section
open Finset Filter OGP.Gain.Pairs OGP.Model GLPrime.Law.Mean
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law.SieveWeight
variable {z : ℂ} {X x y B C : ℝ} {M N n q a b p d H : ℕ}
open OGP.Grid GLPrime.Circle
variable {α : ℝ}
def waveW (M : ℕ) (α : ℝ) (H : ℕ) := Circle.wave (range H) (weight M) α
lemma partial_le (M : ℕ) (α : ℝ) (H : ℕ) :
    ‖waveW M α H‖ ≤ H*height M := by
  rw [waveW,Circle.wave]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (height M) ?_).trans_eq
    (by rw [card_range,nsmul_eq_mul]))
  intro n _
  rw [norm_mul,tone_norm,mul_one];exact weight_le _ _
lemma join (M : ℕ) (α : ℝ) (t r : ℕ) :
    waveW M α (M*t+r) = waveW M α (M*t) + (tone M α)^t * waveW M α r := by
  simp only [waveW,Circle.wave,sum_range_add,mul_sum]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  have he : M*t+n ≡ n [MOD M] := by simp [Nat.ModEq,Nat.add_mod]
  rw [weight_congr he,tone_plus,← tone_pow α M,← pow_mul,tone_pow]
  ring
lemma blocks (M : ℕ) (α : ℝ) (t : ℕ) :
    waveW M α (M*t) = (∑ j ∈ range t, (tone M α)^j) * waveW M α M := by
  induction t with
  | zero => simp [waveW,Circle.wave]
  | succ t ih =>
    rw [Nat.mul_succ,join,ih,sum_range_succ,add_mul]
lemma block (_hM : 0 < M) (α : ℝ) :
    waveW M α M = M*avg M α := by
  have he : waveW M α M = (height M:ℂ)*reduced M α := by
    simp only [waveW,Circle.wave,weight,reduced,sum_filter,mul_sum,ite_mul,mul_ite,zero_mul,mul_zero]
  rw [he,height,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast,avg]
  ring
lemma avg_le (hM : 0 < M) (α : ℝ) : ‖avg M α‖ ≤ height M := by
  have ht := partial_le M α M
  rw [block hM,norm_mul,Complex.norm_natCast] at ht
  exact le_of_mul_le_mul_left ht (Nat.cast_pos.mpr hM)
lemma bounded_rem (hM : 0 < M) (α : ℝ) (H t : ℕ) (ht : 0 < t) {c : ℂ}
    (hc : ‖c‖ ≤ height M)
    (he : ∀ j : ℕ, waveW M α (M*(t*j)) = ↑(M*(t*j):ℕ)*c) :
    ‖waveW M α H - H*c‖ ≤ 2*M*t*height M := by
  let j := H/(M*t)
  let r := H % (M*t)
  have ha : H = M*(t*j)+r := by
    rw [← mul_assoc,add_comm];exact (Nat.mod_add_div H _).symm
  have hb : (r:ℝ) ≤ (M:ℝ)*t := by
    exact_mod_cast (Nat.mod_lt H (Nat.mul_pos hM ht)).le
  rw [ha,join,he,Nat.cast_add,add_mul,add_sub_add_left_eq_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_pow,tone_norm,one_pow,one_mul,norm_mul,Complex.norm_natCast]
  have h := mul_le_mul_of_nonneg_right hb (height_nn M)
  linarith only [partial_le M α r,h,mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg r)]
lemma agree (hM : 0 < M) (hd : denom α ∣ M) (H : ℕ) :
    ‖waveW M α H - H*avg M α‖ ≤ 2*M*height M := by
  simpa only [Nat.cast_one,mul_one] using
    (bounded_rem hM α H 1 one_pos (avg_le hM α) (by
      intro j
      rw [blocks,tone_one.mpr hd,block hM]
      simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_mul]
      ring))
lemma vanish (hM : 0 < M) (hr : denom α = q) (hq : 0 < q) (hd : ¬ q ∣ M) (H : ℕ) :
    ‖waveW M α H‖ ≤ 2*M*q*height M := by
  have hn : tone M α ≠ 1 := fun he => hd (hr ▸ tone_one.mp he)
  simpa only [mul_zero,sub_zero] using
    (bounded_rem hM α H q hq (c:=0) (by simpa using height_nn M) (by
      intro j
      rw [blocks]
      have he : (∑ i ∈ range (q*j), tone M α ^ i) = 0 := by
        apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
        rw [geom_sum_mul,← tone_pow α M,← pow_mul,tone_pow,tone_one.mpr
          (hr ▸ dvd_mul_of_dvd_right (dvd_mul_right q j) M),sub_self,zero_mul]
      rw [he,zero_mul,mul_zero]))
end GLPrime.Law.SieveWeight
end
end

-- Typical.Rational
section
noncomputable section
open Finset Filter OGP.Gain.Pairs OGP.Model GLPrime.Law.Mean
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law.SieveWeight
variable {z : ℂ} {X x y B C : ℝ} {M N n q a b p d H : ℕ}
open GLPrime.Circle OGP.Grid
variable {α : ℝ}
def primesOnly (N : ℕ) := restrictPrime N (fun p => (log p:ℂ))
def diff (N M n : ℕ) := primesOnly N n - weight M n
def Distribution (N : ℕ) (X : ℝ) : Prop :=
  ∀ q : ℕ, 0 < q → (q:ℝ) ≤ √X → ∀ b < q, ∀ H ≤ ⌊X⌋₊,
    |(∑ p ∈ AP.line (good N H) q b, log p) - AP.primary q b H| ≤ X^(3/4:ℝ)
lemma distribution (hN : 0 < N) : ∀ᶠ X : ℝ in atTop, Distribution N X := by
  filter_upwards [AP.progressions,Real.tendsto_sqrt_atTop.eventually_ge_atTop N,
    eventually_ge_atTop (0:ℝ)] with X hp hn hx q hq hr b hb H hH
  have he := hp N 0 hN hn (by simp [Real.sqrt_nonneg]) q hq hr b hb H
    (Nat.cast_nonneg _) ((Nat.le_floor_iff hx).mp hH)
  simpa only [← Nat.cast_zero (R:=ℤ),unsigned_shift] using he
lemma waveP (N H : ℕ) (α : ℝ) :
    Circle.wave (range (H+1)) (primesOnly N) α =
      Circle.wave (good N H) (fun p => (log p:ℂ)) α := by
  rw [Circle.wave,Circle.wave,← restrictSum]
  simp only [primesOnly,restrictPrime,ite_mul,zero_mul]
lemma densities (H q : ℕ) (α : ℝ) :
    (∑ b ∈ range q, (AP.primary q b H:ℂ)*tone b α) = H*avg q α := by
  rw [avg,reduced,sum_filter,← mul_div_assoc,mul_sum,sum_div]
  refine sum_congr rfl fun b _ => ?_
  unfold AP.primary AP.density
  split <;> push_cast <;> ring
lemma prime_arc (ha : Distribution N X) (hq : 0 < q) (hr : (q:ℝ) ≤ √X)
    (hd : denom α ∣ q) (hH : H ≤ ⌊X⌋₊) :
    ‖Circle.wave (range (H+1)) (primesOnly N) α - H*avg q α‖ ≤ q*X^(3/4:ℝ) := by
  have hu (p : ℕ) (_ : p ∈ good N H) : p % q ∈ range q :=
    mem_range.mpr (Nat.mod_lt p hq)
  rw [waveP,Circle.wave,← sum_fiberwise_of_maps_to hu,← densities,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (X^(3/4:ℝ)) ?_).trans_eq
    (by rw [nsmul_eq_mul,card_range]))
  intro b hb
  have he : (∑ p ∈ (good N H).filter (fun p => p % q=b), (log p:ℂ)*tone p α) =
      ((∑ p ∈ AP.line (good N H) q b, log p : ℝ):ℂ)*tone b α := by
    rw [Complex.ofReal_sum,sum_mul,AP.line]
    exact sum_congr rfl fun p hp => by rw [periodic hd p,(mem_filter.mp hp).2]
  rw [he,← sub_mul,norm_mul,tone_norm,mul_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs]
  exact ha q hq hr b (mem_range.mp hb) H hH
lemma separate (N M H : ℕ) (α : ℝ) :
    Circle.wave (range (H+1)) (diff N M) α =
      Circle.wave (range (H+1)) (primesOnly N) α - waveW M α (H+1) := by
  simp only [waveW,Circle.wave,diff,sub_mul,sum_sub_distrib]
lemma matched (ha : Distribution N X) (hM : 0 < M) (hm : (M:ℝ) ≤ √X)
    (hd : denom α ∣ M) (hH : H ≤ ⌊X⌋₊) :
    ‖Circle.wave (range (H+1)) (diff N M) α‖ ≤
      M*X^(3/4:ℝ) + 2*M*height M + height M := by
  have he := agree hM hd (H+1)
  have ht := prime_arc ha hM hm hd hH
  rw [separate]
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at he
  refine le_trans (le_of_eq ?_) ((norm_add_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add ht he)) (by
      rw [norm_neg];exact avg_le hM α : ‖-avg M α‖ ≤ height M)))
  congr 1
  ring
lemma unmatched (ha : Distribution N X) (hM : 0 < M) (hq : 0 < q) (hr : (q:ℝ) ≤ √X)
    (he : denom α = q) (hd : ¬q ∣ M) (hH : H ≤ ⌊X⌋₊) :
    ‖Circle.wave (range (H+1)) (diff N M) α - ↑(H+1:ℕ)*avg q α‖ ≤
      q*X^(3/4:ℝ) + 2*M*q*height M + height q := by
  rw [separate,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  refine le_trans (le_of_eq ?_) ((norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add (prime_arc ha hq hr he.dvd hH)
      (vanish hM he hq hd (H+1)))) (avg_le hq α)))
  congr 1
  ring
end GLPrime.Law.SieveWeight
end
end

-- Typical.Window
section
noncomputable section
open Finset Filter OGP.Gain.Pairs OGP.Model GLPrime.Law.Mean
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law.SieveWeight
variable {z : ℂ} {X x y B C : ℝ} {M N n q a b p d H : ℕ}
open GLPrime.Circle
variable {α T Y : ℝ}
structure Window (X : ℝ) : Prop where
  size : Sized X
  big : 1 ≤ cut X
  mod : (period (center X):ℝ) ≤ cut X
  root : cut X ≤ √X
  pay : cut X ^ 6 ≤ X^(1/4:ℝ)
  spare : 36*cutoff (center X) ≤ cut X
lemma k_small (hy : 1 ≤ y) : cutoff y ≤ y := Real.rpow_le_self_of_one_le hy (by norm_num)
lemma window : ∀ᶠ X : ℝ in atTop, Window X := by
  filter_upwards [sized,log_power_small (by norm_num : (0:ℝ)<1/4) 48,
    Real.tendsto_log_atTop.eventually_ge_atTop 36] with X hs hu hl
  have hp := hs.pos
  have hl₁ : 1 ≤ log X := by linarith
  have hy : 1 ≤ center X := by linarith [hs.base]
  have ht : 1 ≤ cut X := one_le_pow₀ hl₁
  have hw : log X ≤ cut X := le_self_pow₀ hl₁ (by decide : (8:ℕ) ≠ 0)
  have hv : cut X^6 ≤ X^(1/4:ℝ) := by rw [cut,← pow_mul];exact hu
  have hm : 1 ≤ (period (center X):ℝ) := by exact_mod_cast period_pos _
  refine ⟨hs,ht,((le_self_pow₀ hm (by decide : (6:ℕ) ≠ 0)).trans hs.mod_small).trans hw,
    ?_,hv,?_⟩
  · rw [Real.sqrt_eq_rpow]
    exact (le_self_pow₀ ht (by decide : (6:ℕ) ≠ 0)).trans (hv.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith [hs.big]) (by norm_num)))
  have hk := (k_small hy).trans (Real.log_le_self (by linarith : 0 ≤ log X))
  exact (mul_le_mul hl hk (cutoff_pos hs.positive).le (by linarith)).trans
    ((sq _).symm.le.trans (pow_le_pow_right₀ hl₁ (show 2 ≤ 8 by decide)))
lemma small_height (hM : 0 < M) (hm : (M:ℝ) ≤ T) : height M ≤ T :=
  (div_le_self (Nat.cast_nonneg M) (by exact_mod_cast Nat.totient_pos.mpr hM :
    1 ≤ (M.totient:ℝ))).trans hm
lemma ceiling (hT : 1 ≤ T) (hy : 1 ≤ Y) (hq : (q:ℝ) ≤ T)
    (hm : (M:ℝ) ≤ T) (hM : 0 < M) (_hh : 0 ≤ B) (hb : B ≤ T) :
    q*Y + 2*M*q*height M+B ≤ 4*T^3*Y := by
  have ht := zero_lt_one.trans_le hT
  have hp := zero_lt_one.trans_le hy
  have h₁ := mul_le_mul_of_nonneg_right hq hp.le
  have h₂ := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ)≤2))
    hq (Nat.cast_nonneg q) (by positivity)) (small_height hM hm) (height_nn _) (by positivity)
  have h₃ := le_self_pow₀ hT (by decide : (3:ℕ) ≠ 0)
  linarith only [h₁,h₂,h₃,hb,mul_le_mul_of_nonneg_right h₃ hp.le,
    le_mul_of_one_le_right (pow_nonneg ht.le 3) hy]
lemma isolate (hw : Window X) (ha : Distribution N X) (hr : 0 < denom α)
    (hq : (denom α:ℝ) ≤ cut X) :
    ∃ c : ℂ, ‖c‖ ≤ 2/cutoff (center X) ∧ ∀ H ≤ ⌊X⌋₊,
    ‖Circle.wave (range (H+1)) (diff N (period (center X))) α - ↑(H+1:ℕ)*c‖ ≤
      4*cut X^3*X^(3/4:ℝ) := by
  have hs := hw.size
  have ht : 1 ≤ X^(3/4:ℝ) := Real.one_le_rpow (by linarith [hs.big]) (by norm_num)
  have hk := cutoff_pos hs.positive
  have hM := period_pos (center X)
  by_cases hd : denom α ∣ period (center X)
  · refine ⟨0,by rw [norm_zero];positivity,fun H hH => ?_⟩
    rw [mul_zero,sub_zero]
    refine (matched ha hM hs.mod_lt hd hH).trans ?_
    have h := ceiling hw.big ht hw.mod hw.mod hM (height_nn _) (small_height hM hw.mod)
    refine le_trans ?_ h
    have hm : 1 ≤ (period (center X):ℝ) := by exact_mod_cast hM
    have ht' := height_nn (period (center X))
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) hm) ht')) le_rfl
  refine ⟨avg (denom α) α,avg_bound hs.positive hr rfl hd,fun H hH => ?_⟩
  exact (unmatched ha hM hr (hq.trans hw.root) rfl hd hH).trans
    (ceiling hw.big ht hq hw.mod hM (height_nn _) (small_height hr hq))
end GLPrime.Law.SieveWeight
end
end

-- Typical.Single
section
noncomputable section
open Finset Filter OGP.Gain.Pairs OGP.Model GLPrime.Law.Mean
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law.SieveWeight
variable {z : ℂ} {X x y B C : ℝ} {M N n q a b p d H : ℕ}
open GLPrime.Circle MaassReduction HolShift HolShift.Sieve
variable {g : ℕ → ℂ} {S : Finset ℕ}
lemma half_load (S : Finset ℕ) (H : ℕ) :
    loadSum (localB S) (localB ∅) (primes H) =
      (1/2)*loadSum (localB S) (localB S) (primes H) := by
  rw [loadSum,loadSum,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  simp only [loadAt,show localB ∅ p 1 = 1 by simp [localB]]
  ring
def mask (X : ℝ) := prodAt (localB (sievePrimes 1 X 1))
lemma mask_nn (X : ℝ) (n : ℕ) : 0 ≤ mask X n := (under_b _).prod_nn _
lemma single :
    ∀ᶠ X : ℝ in atTop,
    (∑ n ∈ Icc 1 (extent X), mask X n) ≤ rate (extent X) (-1/2) := by
  filter_upwards [sift_load_eventually,eventually_ge_atTop (1:ℝ),
    ext_top.eventually (sieve_log (poly_envelope 0) 0 (by norm_num : (0:ℝ)<3/8) 0)]
    with X hc hx hs
  let S := sievePrimes 1 X 1
  have he : ∀ p ∈ S, ¬p ∣ 1 := fun p hp => (pool_mem (mem_filter.mp hp).1).1.not_dvd_one
  have hl : loadSum (localB S) (localB ∅) (primes (extent X)) ≤
      (-7/8)*OGP.Gain.Pairs.center (extent X) := by
    rw [half_load]
    have hu := hc 1 (by norm_num) (by simpa)
    unfold S
    linarith only [hu]
  have hu := hs 0 0 1 (by decide) (by simp) _ _ (under_b S) (under_b ∅)
    (flat_b he) (flat_b (by simp)) (flat_b (by simp)) _ hl
  have ht : Sieve.slice 0 0 1 (extent X) = Icc 1 (extent X) := by
    ext n;simp [Sieve.slice,Int.modEq_iff_dvd,link,hop]
  have hv (n : ℕ) : prodAt (localB ∅) n = 1 := by simp [prodAt,profile,localB]
  simp only [apSum,ht,hv,mul_one,Nat.cast_one,div_one,
    show (-7:ℝ)/8+3/8= -1/2 by norm_num] at hu
  exact hu
lemma cost_low (hx : Large X) :
    rate (extent X) (-1/2) ≤ 2*X/√(log X) := by
  have hl := hx.lp
  have hb := Real.rpow_le_rpow_of_nonpos hl (ext_logs hx.base).1 (by norm_num : (-1:ℝ)/2 ≤ 0)
  rw [rate]
  refine (mul_le_mul hx.HX hb (Real.rpow_nonneg (hl.trans_le (ext_logs hx.base).1).le _)
    (by linarith [hx.pos])).trans_eq ?_
  rw [neg_div,Real.rpow_neg hl.le,← Real.sqrt_eq_rpow,div_eq_mul_inv]
lemma light_low (hx : Large X) : lightCost X ≤ X/√(log X) := by
  rw [lightCost,Real.sqrt_eq_rpow,div_eq_mul_inv X,← Real.rpow_neg hx.lp.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx.lo (by norm_num)) hx.pos.le
def residual (X : ℝ) (g : ℕ → ℂ) (n : ℕ) := g n - mark (pool X) g n
lemma residue_cost (hn : n ∈ Icc 1 (extent X)) (hg : Bounded g) :
    ‖residual X g n‖^2 ≤ 4*((if n ∈ repeated (pool X) (extent X) then 1 else 0)+mask X n) := by
  obtain ⟨hp,hl⟩ := mem_Icc.mp hn
  have hv := mask_nn X n
  obtain ⟨hc,ht⟩ := replace hg (Q:=pool X) (fun p hp => (pool_mem hp).1)
  by_cases hu : clean (pool X) n
  · rw [residual,hc _ hp hu,sub_self,norm_zero,zero_pow (by decide)]
    positivity
  have he := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
    (add_le_add (hg.1 n hp) (ht n hp))) 2
  refine he.trans ?_
  split
  · linarith
  next hs =>
    have hd : tags (pool X) n = 0 := by
      by_contra! hn
      refine hu ⟨Nat.one_le_iff_ne_zero.mpr hn,fun r hr hd => hs ?_⟩
      exact mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hl),
        Nat.ne_of_gt hp,hd⟩⟩
    rw [mask,(unmarked_outside (show sievePrimes 1 X 1 ⊆ pool X from filter_subset _ _) hd 0).2]
    norm_num
lemma residue_sum :
    ∀ᶠ X : ℝ in atTop, ∀ g : ℕ → ℂ, Bounded g →
    (∑ n ∈ Icc 1 (extent X), ‖residual X g n‖^2) ≤ 24*X/√(log X) := by
  filter_upwards [single,large] with X hs hx g hg
  refine (sum_le_sum fun n hn => residue_cost hn hg).trans ?_
  rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hu : (Icc 1 (extent X)).filter (fun n => n ∈ repeated (pool X) (extent X)) ⊆
      repeated (pool X) (extent X) := fun n hn => (mem_filter.mp hn).2
  have he := (Nat.cast_le.mpr (card_le_card hu)).trans
    ((small_repeated hx).trans (mul_le_mul_of_nonneg_left (light_low hx) (by norm_num)))
  have ht := hs.trans (cost_low hx)
  simp only [div_eq_mul_inv] at he ht ⊢
  linarith only [he,ht]
end GLPrime.Law.SieveWeight
end
end

-- Typical.Major
section
noncomputable section
open Finset Filter OGP.Gain.Pairs OGP.Model GLPrime.Law.Mean
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law.SieveWeight
variable {z : ℂ} {X x y B C : ℝ} {M N n q a b p d H : ℕ}
open GLPrime.Circle
open OGP.Grid (tone tone_norm tone_add)
variable {α β T E : ℝ} {c : ℂ} {f : ℕ → ℂ}
lemma translate (he : 0 ≤ E)
    (h : ∀ n ≤ H, ‖Circle.wave (range (n+1)) f α - ↑(n+1:ℕ)*c‖ ≤ E) (β : ℝ) :
    ‖Circle.wave (range (H+1)) f (α+β)‖ ≤
      E * (1+H*(2*π*|β|)) + (H+1:ℝ)*‖c‖ := by
  let w (i : ℕ) := f i*tone i α-c
  have ht : ∀ n ≤ H, ‖∑ i ∈ range (n+1), w i‖ ≤ E := by
    intro n hn
    rw [show (∑ i ∈ range (n+1), w i) =
      Circle.wave (range (n+1)) f α - ↑(n+1:ℕ)*c by
        rw [Circle.wave];simp only [w,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]]
    exact h n hn
  have hw : Circle.wave (range (H+1)) f (α+β) =
      (∑ i ∈ range (H+1), w i*tone i β) + ∑ i ∈ range (H+1), c*tone i β := by
    rw [Circle.wave,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [tone_add];unfold w;ring
  rw [hw]
  refine (norm_add_le _ _).trans (add_le_add (by_parts β he ht) ((norm_sum_le _ _).trans ?_))
  simp [tone_norm]
lemma arc_pay (hw : Window X) (hb : |β| ≤ cut X^2/X) :
    4*cut X^3*X^(3/4:ℝ) * (1+(⌊X⌋₊:ℝ)*(2*π*|β|)) ≤ X/cutoff (center X) := by
  have ht := hw.big
  have hs := hw.size
  have hp := hs.pos
  have hy := hs.positive
  have hv := zero_lt_one.trans_le ht
  have hk := cutoff_pos hy
  have he : 1+(⌊X⌋₊:ℝ)*(2*π*|β|) ≤ 9*cut X^2 := by
    have hu := mul_le_mul (Nat.floor_le hp.le) (mul_le_mul
      (mul_le_mul_of_nonneg_left Real.pi_lt_four.le (by norm_num : (0:ℝ) ≤ 2)) hb
      (abs_nonneg _) (by norm_num)) (by positivity) hp.le
    rw [← mul_assoc X,show X*(2*4) * (cut X^2/X) = 8*cut X^2 by field_simp;ring] at hu
    linarith only [hu,one_le_pow₀ (n:=2) ht]
  rw [le_div_iff₀ hk]
  calc
    _ ≤ 4*cut X^3*X^(3/4:ℝ) * (9*cut X^2)*cutoff (center X) := by gcongr
    _ = cut X^5 * (36*cutoff (center X)) * X^(3/4:ℝ) := by ring
    _ ≤ cut X^5 * cut X * X^(3/4:ℝ) := by gcongr;exact hw.spare
    _ ≤ X^(1/4:ℝ) * X^(3/4:ℝ) := by
      rw [← pow_succ];gcongr;exact hw.pay
    _ = X := by rw [← Real.rpow_add hp];norm_num
theorem major (hw : Window X) (ha : Distribution N X) (hr : Major X (cut X) α) :
    ‖Circle.wave (range (⌊X⌋₊+1)) (diff N (period (center X))) α‖ ≤
      5*X/cutoff (center X) := by
  obtain ⟨q,a,hq,ht,hb⟩ := hr
  have hs := hw.size
  have hp := hs.pos
  have hv := zero_lt_one.trans_le hw.big
  have hk := cutoff_pos hs.positive
  have hd := divides hq a
  obtain ⟨c,hc,he⟩ := isolate hw ha (Nat.pos_of_dvd_of_pos hd hq)
    ((Nat.cast_le.mpr (Nat.le_of_dvd hq hd)).trans ht)
  have hu := translate (by positivity) he (α-a/q)
  rw [add_sub_cancel] at hu
  refine hu.trans ((add_le_add (arc_pay hw hb)
    (mul_le_mul (show (⌊X⌋₊:ℝ)+1 ≤ 2*X by linarith [Nat.floor_le hp.le,hs.big])
      hc (norm_nonneg _) (by positivity))).trans_eq ?_)
  ring
end GLPrime.Law.SieveWeight
end
end

-- Typical.Mass
section
noncomputable section
open Finset Filter OGP.Gain.Pairs OGP.Model GLPrime.Law.Mean
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law.SieveWeight
variable {z : ℂ} {X x y B C : ℝ} {M N n q a b p d H : ℕ}
open GLPrime.Circle MaassReduction HolShift
open OGP.Grid (tone_norm)
def line (X : ℝ) := range (⌊X⌋₊+1)
def discrepancy (N : ℕ) (X : ℝ) := diff N (period (center X))
def energyQ (N : ℕ) (X : ℝ) (g : ℕ → ℂ) :=
  ∑ h ∈ shifts X, ‖correlation (line X) (discrepancy N X) g h‖^2
lemma norm_sum_p (N : ℕ) (X : ℝ) :
    (∑ n ∈ line X, ‖primesOnly N n‖) = ∑ p ∈ good N X, logwt p := by
  have he : (line X).filter (fun n => n.Prime ∧ ¬n ∣ N) = good N X := by
    ext n
    simp only [line,good,mem_filter,mem_range,mem_Icc,Nat.lt_succ_iff]
    exact ⟨fun h => ⟨⟨h.2.1.two_le,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
  rw [← he,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  unfold primesOnly restrictPrime
  split
  next h =>
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.log_natCast_nonneg _),logwt]
  rw [norm_zero]
lemma height_le (hs : Sized X) : height (period (center X)) ≤ center X :=
  hs.heights.trans (Real.rpow_le_self_of_one_le (by linarith [hs.base]) (by norm_num))
lemma l1 (hs : Sized X) (hp : (∑ p ∈ good N X, logwt p) ≤ 2*X) :
    (∑ p ∈ line X, ‖discrepancy N X p‖) ≤ 4*center X*X := by
  have hh := height_le hs
  have hx := hs.pos
  have hy := hs.positive
  refine (sum_le_sum (s:=line X) fun p _ =>
    (norm_sub_le (primesOnly N p) (weight (period (center X)) p)).trans
      (add_le_add le_rfl ((weight_le _ _).trans hh))).trans ?_
  rw [sum_add_distrib,norm_sum_p,sum_const,nsmul_eq_mul,line,card_range,Nat.cast_add,Nat.cast_one]
  linarith only [hp,hx,mul_le_mul_of_nonneg_right hs.base hx.le,mul_le_mul_of_nonneg_right
    (show (⌊X⌋₊:ℝ)+1 ≤ 2*X by linarith [Nat.floor_le hx.le,hs.big]) hy.le]
lemma absolute_wave (hs : Sized X) (hp : (∑ p ∈ good N X, logwt p) ≤ 2*X) (α : ℝ) :
    ‖Circle.wave (line X) (discrepancy N X) α‖ ≤ 4*center X*X := by
  exact (norm_sum_le _ _).trans (by simpa only [norm_mul,tone_norm,mul_one] using l1 hs hp)
lemma sup (hs : Sized X) (hn : n ∈ line X) (N : ℕ) :
    ‖discrepancy N X n‖ ≤ 2*log X := by
  have hh := ((weight_le _ n).trans (height_le hs)).trans
    (Real.log_le_self (by linarith [hs.log_big] : 0 ≤ log X))
  have hv : ‖primesOnly N n‖ ≤ log X := by
    unfold primesOnly restrictPrime
    split
    next h =>
      rw [Complex.norm_real,Real.norm_of_nonneg (Real.log_natCast_nonneg n)]
      exact Real.log_le_log (Nat.cast_pos.mpr h.1.pos) ((Nat.le_floor_iff hs.pos.le).mp
        (Nat.lt_succ_iff.mp (mem_range.mp hn)))
    rw [norm_zero];linarith [hs.log_big]
  exact (norm_sub_le _ _).trans ((add_le_add hv hh).trans_eq (by ring))
lemma l2 (hs : Sized X) (hp : (∑ p ∈ good N X, logwt p) ≤ 2*X) :
    (∑ p ∈ line X, ‖discrepancy N X p‖^2) ≤ 8*center X*X*log X := by
  have ht : 0 ≤ 2*log X := by linarith [hs.log_big]
  refine le_trans (b:=∑ p ∈ line X, 2*log X*‖discrepancy N X p‖)
    (sum_le_sum fun p hm => ?_) ?_
  · rw [sq];exact mul_le_mul_of_nonneg_right (sup hs hm N) (norm_nonneg _)
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (l1 hs hp) ht).trans_eq (by ring)
lemma arc (hx : Large X) (N : ℕ) (g : ℕ → ℂ) {A B : ℝ}
    (hu : ∀ α : ℝ, ‖Circle.wave (line X) (discrepancy N X) (-α)‖ ≤ A ∨
      ‖Circle.wave (Icc 1 (extent X)) g α‖ ≤ B) :
    energyQ N X g ≤ A^2*(∑ n ∈ Icc 1 (extent X), ‖g n‖^2) +
      B^2*(∑ p ∈ line X, ‖discrepancy N X p‖^2) := by
  have hh : line X ⊆ range (extent X+1) :=
    range_mono (Nat.succ_le_succ (Nat.cast_le.mp ((Nat.floor_le hx.pos.le).trans hx.XH)))
  have ht : Icc 1 (extent X) ⊆ range (extent X+1) :=
    fun _ hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2)
  refine arcs (Nat.succ_pos _) hh ht (shift_range hx) ?_ _ _ hu
  intro h hv p hp
  obtain ⟨hv,he⟩ := mem_Icc.mp hv
  have hw := (Nat.le_floor_iff hx.pos.le).mp he
  have hu := (Nat.le_floor_iff hx.pos.le).mp (Nat.lt_succ_iff.mp (mem_range.mp hp))
  refine mem_Icc.mpr ⟨by omega,Nat.le_floor ?_⟩
  rw [Nat.cast_add]
  linarith only [hw,hu]
end GLPrime.Law.SieveWeight
end
end

-- Typical.Energy
section
noncomputable section
open Finset Filter OGP.Gain.Pairs OGP.Model GLPrime.Law.Mean
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law.SieveWeight
variable {z : ℂ} {X x y B C : ℝ} {M N n q a b p d H : ℕ}
open GLPrime.Circle MaassReduction HolShift
variable {g : ℕ → ℂ}
lemma scales (hy : 1 ≤ y) (hl : y^8 ≤ x) :
    y^2*cutoff y^2 ≤ √x ∧ y*cutoff y^2 ≤ x := by
  have hp := zero_lt_one.trans_le hy
  have hx := (one_le_pow₀ hy).trans hl
  have he : y^2*cutoff y^2 ≤ √x := by
    rw [Real.le_sqrt (by positivity) (by linarith)]
    refine le_trans ?_ hl
    rw [mul_pow,← pow_mul,← pow_mul,show (8:ℕ)=2*2+2*2 by decide,pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cutoff_pos hp).le
      (k_small hy) _) (by positivity)
  exact ⟨he,(mul_le_mul_of_nonneg_right (le_self_pow₀ hy (by decide : (2:ℕ)≠0))
    (sq_nonneg _)).trans (he.trans (Real.sqrt_le_self_iff.mpr (Or.inr hx)))⟩
lemma marked (hw : Window X) (ha : Distribution N X) (hx : Large X)
    (hp : (∑ p ∈ good N X, logwt p) ≤ 2*X)
    (hs : center X^8 ≤ log X) (hg : Bounded g) :
    energyQ N X (mark (pool X) g) ≤ 58*X^3/(cutoff (center X))^2 := by
  have ht := hw.size
  have h : ∀ α : ℝ, ‖Circle.wave (line X) (discrepancy N X) (-α)‖ ≤ 5*X/cutoff (center X) ∨
      ‖Circle.wave (Icc 1 (extent X)) (mark (pool X) g) α‖ ≤ X/log X := by
    intro α
    by_cases hm : Major X (cut X) α
    · exact Or.inl (major hw ha hm.neg)
    exact Or.inr (minor hx hm hg)
  have hy := scales (by linarith [ht.base]) hs
  refine (arc hx N _ h).trans ((add_le_add
    (mul_le_mul_of_nonneg_left (l2_mark hx hg) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (l2 ht hp) (sq_nonneg _))).trans ?_)
  have h₁ := hx.pos
  have h₂ := hx.lp
  have h₃ := cutoff_pos ht.positive
  field_simp
  linarith only [hy.2]
lemma leftover (ht : Sized X) (hx : Large X)
    (hp : (∑ p ∈ good N X, logwt p) ≤ 2*X)
    (hs : center X^8 ≤ log X)
    (he : (∑ n ∈ Icc 1 (extent X), ‖residual X g n‖^2) ≤ 24*X/√(log X)) :
    energyQ N X (residual X g) ≤ 384*X^3/(cutoff (center X))^2 := by
  have h := arc hx N (residual X g) (B:=0) (fun α => Or.inl (absolute_wave ht hp _))
  rw [zero_pow (by norm_num),zero_mul,add_zero] at h
  refine h.trans ((mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_)
  have h₁ := hx.pos
  have h₂ := hx.lp
  have h₃ := cutoff_pos ht.positive
  have hy := scales (by linarith [ht.base]) hs
  field_simp
  linarith only [hy.1]
lemma split_energy (N : ℕ) (X : ℝ) (g : ℕ → ℂ) :
    energyQ N X g ≤ 2*energyQ N X (mark (pool X) g) + 2*energyQ N X (residual X g) := by
  simp only [energyQ,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun h _ => ?_
  have he : correlation (line X) (discrepancy N X) (residual X g) h =
      correlation (line X) (discrepancy N X) g h -
      correlation (line X) (discrepancy N X) (mark (pool X) g) h := by
    simp only [correlation,residual,mul_sub,sum_sub_distrib]
  rw [he]
  exact sq_pair _ _
theorem compare (hN : 0 < N) :
    ∀ᶠ X : ℝ in atTop, ∀ g : ℕ → ℂ, Bounded g →
      energyQ N X g ≤ 884*X^3/(cutoff (center X))^2 := by
  filter_upwards [window,distribution hN,large,total_bound,below_log 8,residue_sum]
    with X hw ha hx hp hs he g hg
  have hu := marked hw ha hx (hp N) hs hg
  have hv := leftover hw.size hx (hp N) hs (he g hg)
  refine (split_energy N X g).trans ?_
  simp only [div_eq_mul_inv] at hu hv ⊢
  linarith only [hu,hv]
end GLPrime.Law.SieveWeight
end
end

end Ogp01AnglesTypicalProof
