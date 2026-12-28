import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalFiniteComparison
-- SPDX-License-Identifier: Apache-2.0

open Ogp01AnglesFixedProof

section
/-! Selection of the scale from the logarithm of the original integer. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open HeckeResearch.Sampling HeckeResearch.Windows HeckeResearch.Scaling
open HeckeResearch.Readings HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
namespace HeckeResearch.Scales
noncomputable section

variable {p B P n m t : ℕ} {K₀ C₀ : ℝ}

def step (n : ℕ) := ⌈log n ^ (1/32:ℝ)⌉₊
def digits (p t : ℕ) := t^32 / (2^40*p)
def length (p t : ℕ) := t^40 + 2*digits p t

structure Regime (p B P n m t : ℕ) (K₀ C₀ : ℝ) : Prop where
  odd : 2 < p
  prime : p.Prime
  huge : 10^20 * p ≤ t
  fixed : B ≤ t
  cutoff : P+30 ≤ t
  bound : K₀ ∈ Set.Icc (0:ℝ) t
  cost : C₀ ≤ t
  moment : Gaussian.cubic 1 ≤ (t:ℝ)
  fast : t^50 ≤ p^t
  start : 1 ≤ n
  log_lo : (t:ℝ)^32 ≤ 2^32*log n
  log_hi : log n ≤ (t:ℝ)^32
  degree : 2 ≤ m
  size : m ≤ 4*t^4

lemma step_high : Tendsto step atTop atTop := by
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/32)).comp hlog
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [h.eventually_ge_atTop (k:ℝ)] with n hn
  exact Nat.cast_le.mp (hn.trans (Nat.le_ceil _))

lemma fast {p : ℕ} (hp : 2 < p) : ∀ᶠ t : ℕ in atTop, t^50 ≤ p^t := by
  have hp' : (1:ℝ)<p := by exact_mod_cast (by omega : 1 < p)
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) 50 hp').bound one_pos
  filter_upwards [h] with t ht
  simp only [Real.norm_eq_abs,abs_of_nonneg (by positivity : (0:ℝ) ≤ (t:ℝ)^50),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (p:ℝ)^t),one_mul] at ht
  exact_mod_cast ht

lemma step_bounds (h : 1 ≤ log n) :
    (step n:ℝ)^32 ≤ 2^32*log n ∧ log n ≤ (step n:ℝ)^32 ∧
    2 ≤ 2*HeckeShadow.order n ∧ 2*HeckeShadow.order n ≤ 4*(step n)^4 := by
  let x := log n ^ (1/32:ℝ)
  have hx : 1 ≤ x := one_le_rpow h (by norm_num)
  have hl := log_natCast_nonneg n
  have hh : x ≤ step n := Nat.le_ceil x
  have hu : (step n:ℝ) ≤ 2*x := by
    have hi : (step n:ℝ) < x+1 := Nat.ceil_lt_add_one (zero_le_one.trans hx)
    linarith
  have e : x^32 = log n := by
    unfold x
    rw [← rpow_mul_natCast hl]; norm_num
  have f : x^4 = log n ^ (1/8:ℝ) := by
    unfold x
    rw [← rpow_mul_natCast hl]; norm_num
  have hd : 1 ≤ ⌊x^4⌋₊ := Nat.le_floor (by simpa using one_le_pow₀ hx (n:=4))
  have hb : ⌊x^4⌋₊ ≤ (step n)^4 := by
    have hi : (↑⌊x^4⌋₊:ℝ) ≤ (step n:ℝ)^4 :=
      (Nat.floor_le (by positivity : 0 ≤ x^4)).trans (by gcongr)
    exact_mod_cast hi
  unfold HeckeShadow.order
  rw [← f]
  refine ⟨?_,?_,by omega,by omega⟩
  · simpa only [mul_pow,e] using pow_le_pow_left₀ (by positivity) hu 32
  simpa only [e] using pow_le_pow_left₀ (by positivity) hh 32

theorem stages (p B P : ℕ) (ho : 2 < p) (hp : p.Prime) (K₀ C₀ : ℝ)
    (hK : 0 < K₀) :
    ∀ᶠ n : ℕ in atTop, Regime p B P n (2*HeckeShadow.order n) (step n) K₀ C₀ := by
  have hs := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp step_high
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [step_high.eventually_ge_atTop (10^20*p),step_high.eventually_ge_atTop B,
    step_high.eventually_ge_atTop (P+30),hs.eventually_ge_atTop K₀,hs.eventually_ge_atTop C₀,
    hs.eventually_ge_atTop (Gaussian.cubic 1),step_high.eventually (fast ho),
    eventually_ge_atTop 1,hl.eventually_ge_atTop 1] with n h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  obtain ⟨lo,hi,d,m⟩ := step_bounds (n:=n) h₉
  exact ⟨ho,hp,h₁,h₂,h₃,⟨hK.le,h₄⟩,h₅,h₆,h₇,h₈,lo,hi,d,m⟩

end
end HeckeResearch.Scales
end

section
/-! Elementary comparisons between the integral exponents. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open HeckeResearch.Sampling HeckeResearch.Windows HeckeResearch.Scaling
open HeckeResearch.Readings HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
namespace HeckeResearch.Scales
noncomputable section

variable {p B P n m t : ℕ} {K₀ C₀ : ℝ}
namespace Regime
variable (h : Regime p B P n m t K₀ C₀)
include h

lemma huge' : 10^20 ≤ t := by
  exact (Nat.le_mul_of_pos_right _ h.prime.pos).trans h.huge

lemma large : 100000000 ≤ t := by have := h.huge'; omega
lemma tpos : 0 < t := by have := h.large;omega
lemma high : 1 ≤ t := h.tpos
lemma p_le : p ≤ t := by have := h.huge;omega
lemma pr : (1:ℝ) < p := by exact_mod_cast h.prime.one_lt
lemma tp : (1:ℝ) ≤ t := by exact_mod_cast h.high
lemma gt : 10000 ≤ p^t :=
  le_trans (by have := h.large;omega : 10000 ≤ t) ((Nat.le_self_pow (by decide : 50 ≠ 0) t).trans h.fast)

lemma mono {i j : ℕ} (hij : i ≤ j) : t^i ≤ t^j := pow_le_pow_right₀ h.high hij
lemma tpow (k : ℕ) (hk : k ≠ 0) : t ≤ t^k := by
  simpa using h.mono (Nat.one_le_iff_ne_zero.mpr hk)
lemma one (k : ℕ) : 1 ≤ t^k := one_le_pow₀ h.high
lemma grow {i j c : ℕ} (hc : c ≤ 100000000) (hij : i < j) : c*t^i ≤ t^j := by
  calc
    _ ≤ t*t^i := Nat.mul_le_mul_right _ (hc.trans h.large)
    _ = t^(i+1) := (pow_succ' ..).symm
    _ ≤ _ := h.mono hij

lemma fast_ge {i : ℕ} (hi : i ≤ 50) : t^i ≤ p^t := (h.mono hi).trans h.fast
lemma fast_le : t ≤ p^t := (h.tpow 50 (by decide)).trans h.fast
lemma reserve : 60*t ≤ t^2 := by simpa using h.grow (by decide : 60 ≤ 100000000) (by decide : 1<2)

lemma digit_low : 10000*t^31 ≤ digits p t := by
  apply (Nat.le_div_iff_mul_le (by have := h.prime.pos; positivity : 0 < 2^40*p)).mpr
  calc
    _ = t^31*((10000*2^40)*p) := by ring
    _ ≤ t^31*t := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _
      (by decide : 10000*2^40 ≤ 10^20)).trans h.huge)
    _ = _ := (pow_succ ..).symm

omit h in
lemma digit_high : digits p t ≤ t^32 := Nat.div_le_self ..

lemma density_low : t^14 ≤ digits p t := by
  have h₁ := h.mono (by decide : 14 ≤ 31)
  have h₂ := h.digit_low
  omega

lemma cut_le : 8*t^19 ≤ digits p t := by
  have := h.digit_low
  have := h.mono (by decide : 19 ≤ 31)
  omega

lemma length_hi : length p t ≤ t^41 := by
  unfold length
  have hl := digit_high (p:=p) (t:=t)
  have hh := h.mono (by decide : 32 ≤ 40)
  have := h.grow (by decide : 3 ≤ 100000000) (by decide : 40 < 41)
  omega

omit h in
lemma length_low : t^40 ≤ length p t := Nat.le_add_right _ _

end Regime

end
end HeckeResearch.Scales
end

section
/-! Dimension, the loss per coefficient, and the remaining independent digits. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open HeckeResearch.Sampling HeckeResearch.Windows HeckeResearch.Scaling
open HeckeResearch.Readings HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
namespace HeckeResearch.Scales
noncomputable section

variable {p B P n m t : ℕ} {K₀ C₀ : ℝ}
namespace Regime
variable (h : Regime p B P n m t K₀ C₀)
include h

lemma twice : 2*m + 1 ≤ 9*t^4 := by have := h.size;have := h.one 4;omega

lemma w : weight m ≤ 44*t^4 := Nat.mul_le_mul_left 11 h.size |>.trans_eq (by ring)

lemma w' : weight m + 7 ≤ t^5 := by
  have := h.w
  have := h.one 4
  have := h.grow (by decide : 51 ≤ 100000000) (by decide : 4 < 5)
  omega

lemma w_exp : t^32 * (weight m + 7) ≤ t^40 := by
  refine (Nat.mul_le_mul_left _ h.w').trans ?_
  rw [← pow_add]
  exact h.mono (by decide)

lemma rank : Sampling.size m ≤ 324*t^12 := by
  refine (sizeAxis m).trans ?_
  calc
    _ ≤ (4*t^4)*(9*t^4)^2 := Nat.mul_le_mul h.size (Nat.pow_le_pow_left h.twice 2)
    _ = _ := by ring

lemma rank' : Sampling.size m + 2 ≤ t^13 := by
  have := h.rank
  have := h.one 12
  have := h.grow (by decide : 326 ≤ 100000000) (by decide : 12 < 13)
  omega

lemma room : Word.Error.room (Sampling.size m) (digits p t) (t^2) (t^19) := by
  have h₁ : Sampling.size m * t^19 ≤ 324*t^31 := by
    exact (Nat.mul_le_mul_right _ h.rank).trans_eq (by ring)
  have h₂ : t^2 * (Sampling.size m * Sampling.size m + 1) ≤ 2*t^28 := by
    have hu : Sampling.size m ≤ t^13 := by have := h.rank';omega
    have hv : 1 ≤ t^13*t^13 := Nat.mul_pos (h.one _) (h.one _)
    calc
      _ ≤ t^2 * (t^13 * t^13 + t^13 * t^13) := by gcongr
      _ = _ := by ring
  have h₃ := h.mono (by decide : 28 ≤ 31)
  have h₄ := h.digit_low
  have h₅ := h.one 31
  unfold Word.Error.room
  omega

lemma mass : Scaling.mass m ≤ (p:ℝ)^t := by
  have h₂ : m + 2 ≤ 6*t^4 := by have := h.size;have := h.one 4;omega
  have hm : m*(m+2)*(2*m+1) ≤ p^t := by
    calc
      _ ≤ (4*t^4)*(6*t^4)*(9*t^4) :=
        Nat.mul_le_mul (Nat.mul_le_mul h.size h₂) h.twice
      _ = 216*t^12 := by ring
      _ ≤ _ := (h.grow (by decide) (by decide : 12 < 13)).trans (h.fast_ge (by decide))
  unfold Scaling.mass
  exact_mod_cast hm

lemma degree_cap : 2*m + 1 ≤ p^t :=
  h.twice.trans ((h.grow (by decide) (by decide : 4 < 5)).trans (h.fast_ge (by decide)))

lemma weight_cap : weight m ≤ p^t :=
  h.w.trans ((h.grow (by decide) (by decide : 4 < 5)).trans (h.fast_ge (by decide)))

lemma short_exp : 41*t^14 * weight m + t + t^2 ≤ t^19 := by
  have h₁ : 41*t^14 * weight m ≤ 1804*t^18 :=
    (Nat.mul_le_mul_left _ h.w).trans_eq (by ring)
  have := h.tpow 18 (by decide)
  have := h.mono (by decide : 2 ≤ 18)
  have := h.grow (by decide : 1806 ≤ 100000000) (by decide : 18 < 19)
  omega

lemma degree_exp : 2*weight m ≤ t^19 := by
  have := h.w
  have := h.grow (by decide : 88 ≤ 100000000) (by decide : 4 < 19)
  omega

end Regime

end
end HeckeResearch.Scales
end

section
/-! A common precision below the logarithm of the color budget. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open HeckeResearch.Sampling HeckeResearch.Windows HeckeResearch.Scaling
open HeckeResearch.Readings HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
namespace HeckeResearch.Scales
noncomputable section

variable {p B P n m t : ℕ} {K₀ C₀ : ℝ}
namespace Regime
variable (h : Regime p B P n m t K₀ C₀)
include h

lemma sym_cost : Sampling.cost B t (2*m) ≤ 500*t^9 := by
  have h₁ : B+t ≤ 2*t := by have := h.fixed;omega
  have h₂ : Sampling.fee B t (2*m) ≤ 162*t^9 := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul h₁ h.twice) h.twice).trans_eq ?_
    ring
  have := h.mono (by decide : 4 ≤ 9)
  have := h.size
  unfold Sampling.cost
  omega

lemma sink_cost : sinkLoss B m ≤ 2200*t^12 := by
  have h₁ : B+2*m ≤ 9*t^4 := by
    have := h.fixed
    have := h.size
    have := h.tpow 4 (by decide)
    omega
  have h₂ : DeltaShadowAngles.GLPrime.Fiber.fee B (2*m) ≤ 729*t^12 :=
    (Nat.mul_le_mul (Nat.mul_le_mul h₁ h.twice) h.twice).trans_eq (by ring)
  have := h.mono (by decide : 4 ≤ 12)
  have := h.size
  unfold sinkLoss DeltaShadowAngles.GLPrime.Fiber.precision
  omega

lemma mixed_cost : coarse B t m ≤ 4201*t^13 := by
  have h₁ : m * Sampling.cost B t (2*m) ≤ 2000*t^13 :=
    (Nat.mul_le_mul h.size h.sym_cost).trans_eq (by ring)
  have := h.sink_cost
  have := h.mono (by decide : 12 ≤ 13)
  have := h.one 13
  unfold coarse jointLoss
  omega

lemma coarse_low : 5*coarse B t m + 300 ≤ t^14 := by
  have := h.mixed_cost
  have := h.one 13
  have := h.grow (by decide : 21305 ≤ 100000000) (by decide : 13 < 14)
  omega

lemma tall : coarse B t m ≤ length p t := by
  have := h.coarse_low
  have := h.density_low
  unfold length
  omega

lemma fit : jointLoss B t m + digits p t ≤ length p t := by
  have hc := h.coarse_low
  have := h.density_low
  unfold coarse at hc
  unfold length
  omega

lemma color : demand p B t m * 10 ≤ (p:ℝ)^(t^14) := by
  have hc : (300:ℝ) ≤ (p:ℝ)^300 := by
    have hp : (2:ℝ) ≤ p := by exact_mod_cast h.odd.le
    exact (by norm_num : (300:ℝ) ≤ 2^9).trans ((pow_le_pow_left₀ (by norm_num) hp 9).trans
      (pow_le_pow_right₀ h.pr.le (by decide)))
  calc
    _ = (p:ℝ)^(5*coarse B t m)*300 := by unfold demand;ring
    _ ≤ (p:ℝ)^(5*coarse B t m)*(p:ℝ)^300 := by gcongr
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ h.pr.le h.coarse_low

lemma logp : 1 ≤ log p := by
  have he : (3:ℝ) ≤ p := by exact_mod_cast h.odd
  rw [le_log_iff_exp_le (by linarith : (0:ℝ)<p)]
  linarith only [exp_one_lt_d9,he]

lemma separation : 2*exp ((Sampling.size m:ℝ)+2) ≤ (p:ℝ)^(t^14) := by
  have hp : (0:ℝ)<p := zero_lt_one.trans h.pr
  have hv : Sampling.size m + 2 + 1 ≤ t^14 := by
    have := h.grow (by decide : 2 ≤ 100000000) (by decide : 13 < 14)
    have := h.one 13
    have := h.rank'
    omega
  have hr : (Sampling.size m:ℝ) + 2 + 1 ≤ ↑(t^14:ℕ) := by exact_mod_cast hv
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_pow,log_exp]
  exact (by linarith only [hr,log_two_lt_d9] : _ ≤ (↑(t^14:ℕ):ℝ)).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) h.logp)

end Regime

end
end HeckeResearch.Scales
end

section
/-! The polynomial scales lie between the precision requirement and the original size. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open HeckeResearch.Sampling HeckeResearch.Windows HeckeResearch.Scaling
open HeckeResearch.Readings HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
namespace HeckeResearch.Scales
noncomputable section

variable {p B P n m t : ℕ} {K₀ C₀ : ℝ}

def colors (p t : ℕ) : ℝ := (p:ℝ)^(t^14)
def block (p t : ℕ) : ℝ := (p:ℝ)^digits p t

structure Separated (G C J X : ℝ) : Prop where
  big : 10000 ≤ G
  color : G^60 ≤ C
  block : C ≤ J
  size : J^100 ≤ X

namespace Regime
variable (h : Regime p B P n m t K₀ C₀)
include h

lemma pp : (0:ℝ) < p := zero_lt_one.trans h.pr
lemma nn : (0:ℝ) < n := Nat.cast_pos.mpr h.start
lemma cp : 0 < colors p t := pow_pos h.pp _
lemma bp : 0 < block p t := pow_pos h.pp _

lemma log_le : log p ≤ p := log_le_self h.pp.le

lemma upper : (n:ℝ) ≤ (p:ℝ)^(t^32) := by
  rw [← log_le_log_iff h.nn (pow_pos h.pp _),log_pow]
  exact h.log_hi.trans (by rw [Nat.cast_pow];exact le_mul_of_one_le_right (by positivity) h.logp)

lemma lower : (block p t)^100 ≤ n := by
  have h₁ : 2^32*(digits p t*100*p) ≤ t^32 := by
    calc
      _ = digits p t * ((2^32*100)*p) := by ring
      _ ≤ digits p t * (2^40*p) := by gcongr;decide
      _ ≤ _ := Nat.div_mul_le_self _ _
  have h₂ : (2:ℝ)^32*(digits p t*100*p) ≤ (t:ℝ)^32 := by exact_mod_cast h₁
  have h₃ := le_of_mul_le_mul_left (h₂.trans h.log_lo) (by norm_num : (0:ℝ)<2^32)
  rw [← log_le_log_iff (pow_pos h.bp _) h.nn,block,← pow_mul,log_pow,Nat.cast_mul,
    Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left h.log_le (by positivity)).trans h₃

lemma sep : Separated (↑(p^t : ℕ)) (colors p t) (block p t) n := by
  refine ⟨by exact_mod_cast h.gt,?_,?_,h.lower⟩
  · rw [Nat.cast_pow,← pow_mul,colors]
    apply pow_le_pow_right₀ h.pr.le
    rw [mul_comm]
    exact h.reserve.trans (h.mono (by decide))
  exact pow_le_pow_right₀ h.pr.le h.density_low

lemma room_big : (n:ℝ)^(weight m+7) ≤ (p:ℝ)^(t^40) := by
  refine (pow_le_pow_left₀ h.nn.le h.upper _).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ h.pr.le h.w_exp

lemma u_bound :
    (colors p t * colors p t^40)^weight m * (2*m+1:ℝ) * (p:ℝ)^(t^2) ≤ (p:ℝ)^(t^19) := by
  have hp := h.pp
  have hc := h.cp
  have hd : (2*m+1:ℝ) ≤ (p:ℝ)^t := by exact_mod_cast h.degree_cap
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
    (by positivity : 0 ≤ (colors p t*colors p t^40)^weight m)) (by positivity)).trans ?_
  rw [mul_comm (colors p t),← pow_succ,colors,← pow_mul,← pow_mul,← pow_add,← pow_add]
  apply pow_le_pow_right₀ h.pr.le
  rw [mul_comm (t^14),mul_right_comm (40+1) (weight m)]
  exact h.short_exp

lemma four : (4:ℝ)^weight m ≤ (p:ℝ)^(t^19) := by
  have h₂ : (2:ℝ) ≤ p := by exact_mod_cast h.odd.le
  have h₄ : 4 ≤ (p:ℝ)^2 := (by norm_num : (4:ℝ) ≤ 2^2).trans (by gcongr)
  refine (pow_le_pow_left₀ (by norm_num) h₄ _).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ h.pr.le h.degree_exp

end Regime

end
end HeckeResearch.Scales
end

section
/-! Basic powers of the four separated scales. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open HeckeResearch.Sampling HeckeResearch.Windows HeckeResearch.Scaling
open HeckeResearch.Readings HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
namespace HeckeResearch.Scales
noncomputable section

variable {G C J X : ℝ}
namespace Separated
variable (h : Separated G C J X)
include h

lemma g1 : 1 ≤ G := by linarith only [h.big]
lemma g0 : 0 < G := zero_lt_one.trans_le h.g1
lemma gc : G ≤ C := (le_self_pow₀ h.g1 (by decide)).trans h.color
lemma c1 : 1 ≤ C := h.g1.trans h.gc
lemma c0 : 0 < C := h.g0.trans_le h.gc
lemma cbig : 10000 ≤ C := h.big.trans h.gc
lemma gj : G ≤ J := h.gc.trans h.block
lemma jbig : 10000 ≤ J := h.big.trans h.gj
lemma j1 : 1 ≤ J := h.g1.trans h.gj
lemma j0 : 0 < J := h.g0.trans_le h.gj
lemma jx : J ≤ X := (le_self_pow₀ h.j1 (by decide)).trans h.size
lemma cx : C ≤ X := h.block.trans h.jx
lemma xbig : 10000 ≤ X := h.cbig.trans h.cx
lemma x1 : 1 ≤ X := h.j1.trans h.jx
lemma x0 : 0 < X := h.j0.trans_le h.jx

lemma cg {k : ℕ} (hk : k ≤ 60) : G^k ≤ C :=
  (pow_le_pow_right₀ h.g1 hk).trans h.color

lemma to_x {k : ℕ} (hk : k ≤ 100) : J^k ≤ X :=
  (pow_le_pow_right₀ h.j1 hk).trans h.size

lemma to_half {k : ℕ} (hk : k < 100) : J^k ≤ X/2 := by
  rw [le_div_iff₀ (by norm_num)]
  have hj : 2 ≤ J := by linarith only [h.jbig]
  exact (mul_le_mul_of_nonneg_left hj (pow_nonneg h.j0.le k)).trans
    (by rw [← pow_succ];exact h.to_x hk)

lemma to_large {k : ℕ} (hk : k < 100) : 8*J^k ≤ X := by
  have hj : 8 ≤ J := by linarith only [h.jbig]
  exact (mul_le_mul_of_nonneg_right hj (pow_nonneg h.j0.le k)).trans
    (by rw [← pow_succ'];exact h.to_x hk)

lemma from_c {k : ℕ} (hk : k ≤ 100) : C^k ≤ X :=
  (pow_le_pow_left₀ h.c0.le h.block _).trans (h.to_x hk)

lemma half : C^40 ≤ X/2 :=
  (pow_le_pow_left₀ h.c0.le h.block _).trans (h.to_half (by decide))

lemma cxlog (hl : log X ≤ G) : log (C * X) ≤ C^4 := by
  rw [log_mul h.c0.ne' h.x0.ne']
  have hh := (log_le_self h.c0.le)
  have hf : C*2 ≤ C^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by linarith only [h.cbig]) h.c0.le
  exact (by linarith only [hl,hh,h.gc,hf] : log C+log X ≤ C^2).trans
    (pow_le_pow_right₀ h.c1 (by decide))

lemma price_le : price C (C^4) X ≤ 1/J^4 := by
  have hc := h.c0
  have hx := h.x0
  have hj := h.j0
  have hx' := sqrt_pos_of_pos hx
  have hr : √(C^4) = C^2 := by rw [show (4:ℕ)=2*2 by rfl,pow_mul,sqrt_sq (by positivity)]
  have hu : 3*C^3*J^4 ≤ √X := by
    apply le_sqrt_of_sq_le
    calc
      _ ≤ (J*J^3*J^4)^2 := by
        have h₃ : 3 ≤ J := by linarith only [h.jbig]
        gcongr
        exact h.block
      _ = J^16 := by ring
      _ ≤ _ := h.to_x (by decide)
  rw [price,hr,le_div_iff₀ (by positivity)]
  calc
    _ = (3*C^3*J^4) * √X / X := by ring
    _ ≤ √X * √X / X := by gcongr
    _ = _ := by rw [mul_self_sqrt hx.le,div_self hx.ne']

end Separated

end
end HeckeResearch.Scales
end
