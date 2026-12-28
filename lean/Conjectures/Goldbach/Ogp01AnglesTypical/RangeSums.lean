import Conjectures.Goldbach.Ogp01AnglesTypical.Book087Riesz
import Conjectures.Goldbach.Ogp01AnglesTypical.RangeBump
import Conjectures.Goldbach.Ogp01AnglesTypical.RangeLogarithms
import Mathlib
-- SPDX-License-Identifier: Apache-2.0
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7 CurveBSD.BSD.P7.Graph

namespace Ogp01AnglesTypicalProof

-- Swell.Calibrate
section
/-! Removing the normalization on the Hecke coefficient after integration. -/
noncomputable section
open NumberField Finset CurveBSD.BSD P7
open scoped Matrix Classical
namespace GLPrime.Swell
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
variable {e : E →+* ℚ_[p]} {B C m k q n : ℕ} [NeZero q] {ρ : GQ →* M₂ ℚ_[p]}
variable (v : LocalBase e) [Places E] (a : Primitive ρ m) (T : Witness ρ B C m k q)

open Graph Real
variable {w P b t : ℕ} {x y δ z : ℝ}
variable {ι : E →+* ℂ} {f : ℕ → ℂ}

def term (f : ℕ → ℂ) (w m P q b : ℕ) (r : Nat.Primes) : ℂ :=
  (log (size r):ℂ) * masked f m P q b r / ((size r ^ degree w m:ℝ):ℂ)

def raw (f : ℕ → ℂ) (w m P q b : ℕ) (x : ℝ) (r : Nat.Primes) : ℂ :=
  ((x ^ (1-degree w m):ℝ):ℂ) * charges (masked f m P q b) r

omit [NeZero q] in
lemma unweight (hx : 0 < x) (r : Nat.Primes) :
    ((ratioAt x r ^ (degree w m-1):ℝ):ℂ) * raw f w m P q b x r = term f w m P q b r := by
  have hr := size_pos r
  have hv : ratioAt x r ^ (degree w m-1) * x ^ (1-degree w m) * weight r =
      log (size r) / (size r ^ degree w m) := by
    rw [ratioAt,weight,Real.div_rpow hx.le hr.le,
      Real.rpow_sub hx,Real.rpow_sub hr,Real.rpow_sub hx,rpow_one,rpow_one]
    field_simp
  rw [raw,charges,← mul_assoc,← mul_assoc,← Complex.ofReal_mul,← Complex.ofReal_mul,hv,
    Complex.ofReal_div,term]
  ring

omit [NumberField E] [Places E] [NeZero q] in
lemma prime_mask_bound (L : Origin ρ e ι f w B P) (r : Nat.Primes) :
    ‖masked f m P q b r‖ ≤ (m+1:ℝ)*size r ^ degree w m := by
  have hr := size_pos r
  unfold masked
  split
  · rw [norm_zero];positivity
  · rename_i h
    have hp' : P ≤ r.val := by
      rw [omitted,mem_primes,not_le] at h
      exact Nat.cast_le.mp (le_trans (le_add_of_nonneg_right (Nat.cast_nonneg q)) h.le)
    obtain ⟨u,hu,_,hd⟩ := L.data r hp' m
    split
    · rw [← hu]
      exact hd ι
    rw [norm_zero];positivity

omit [NumberField E] [Places E] [NeZero q] in
lemma term_bound (L : Origin ρ e ι f w B P) (r : Nat.Primes) :
    ‖term f w m P q b r‖ ≤ (m+1:ℝ) * log (size r) := by
  have hr := size_pos r
  have hl := log_pos (one_lt_size r)
  rw [term,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos hl,abs_of_pos (Real.rpow_pos_of_pos hr _),
    div_le_iff₀ (Real.rpow_pos_of_pos hr _)]
  exact (mul_le_mul_of_nonneg_left (prime_mask_bound L _) hl.le).trans_eq (by ring)

omit [NumberField E] [Places E] [NeZero q] in
lemma weight_bound (G : Window z x) (L : Origin ρ e ι f w B P) (ha : 1 ≤ degree w m)
    (hm : ((m+1:ℕ):ℝ) ≤ z) (r : Nat.Primes) (hr : 1 ≤ ratioAt x r) :
    ‖raw f w m P q b x r‖ ≤ levels z := by
  have ht := term_bound (m:=m) (q:=q) (b:=b) L r
  have hl := one_le_rpow hr (sub_nonneg.mpr ha)
  have hh := zero_le_one.trans hl
  rw [← unweight G.xp,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh] at ht
  push_cast at hm
  have h₁ := (log_le_log (size_pos r) (at_le hr)).trans G.upper
  have h₂ := (le_mul_of_one_le_left (norm_nonneg _) hl).trans ht
  exact h₂.trans ((mul_le_mul hm h₁ (log_pos (one_lt_size r)).le G.pos.le).trans
    (by rw [← pow_succ'];exact G.slow _ _))

omit [NeZero q] in
lemma transfer (hx : 0 < x) (Y : ℝ) :
    average (primes Y) (ratioAt x) (raw f w m P q b x) δ t y =
      ((x ^ (1-degree w m):ℝ):ℂ) * standardSum f m P q b t x Y δ y := by
  rw [average,standardSum,score,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [raw,mul_assoc,profile,window,site,exp_neg,exp_log (div_pos (size_pos r) hx),inv_div]
  rfl

end GLPrime.Swell
end
end

-- Swell.Dyadic
section
/-! Uniform estimates for sharp sums of normalized Hecke eigenvalues on a dyadic interval. -/
noncomputable section
open NumberField Finset CurveBSD.BSD P7
open scoped Matrix Classical
namespace GLPrime.Swell
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
variable {e : E →+* ℚ_[p]} {B C m k q n : ℕ} [NeZero q] {ρ : GQ →* M₂ ℚ_[p]}
variable (v : LocalBase e) [Places E] (a : Primitive ρ m) (T : Witness ρ B C m k q)

open Real Arch
variable {ι : E →+* ℂ} {z x A K : ℝ} {w P t : ℕ} {v : LocalBase e}
namespace Project
variable (H : Project v ι B P w m t z A K) (G : Window z x)
include H G

open Graph
variable {f : ℕ → ℂ} {b : ℕ}

lemma averaged (L : Origin ρ e ι f w B P) (hb : Barrier A K) (hk : 0 < K)
    (hm : 0 < m) (hq : (q:ℝ) ≤ levels z^2)
    (y : ℝ) (hl : 1/2 ≤ y) (hy : y ≤ 2) :
    ‖average (primes (bufferZ z*x)) (ratioAt x) (raw f w m P q b x) (widthZ z) t y‖ ≤
      bufferZ z * x ^ (1-1/8:ℝ) := by
  have hx := G.xp
  rw [transfer hx,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hx _)]
  refine (mul_le_mul_of_nonneg_left
    (H.bound G L hb hk hm hq b H.wd_le (wd_pos z).le hl hy) (by positivity)).trans_eq ?_
  rw [mul_left_comm,← Real.rpow_add hx,
    show (1-degree w m) + (degree w m-1/8) = 1-1/8 by ring]

lemma part (L : Origin ρ e ι f w B P) (hb : Barrier A K) (hk : 0 < K)
    (hm : 0 < m) (ha : 1 ≤ degree w m) (hq : (q:ℝ) ≤ levels z^2)
    (a : ℝ) (hl : 1 ≤ a) :
    ‖∑ r ∈ slice (primes (bufferZ z*x)) (ratioAt x) a, raw f w m P q b x r‖ ≤
      x / levels z^80 := by
  have hx := G.xp
  have hB := bz_pos z
  let S := primes (bufferZ z*x)
  have h := fun r (hr : r ∈ slice S (ratioAt x) a) =>
    weight_bound (q:=q) (b:=b) G L ha H.capacity.sym r (hl.trans (mem_filter.mp hr).2.1)
  refine (threshold S (ratioAt x) (raw f w m P q b x) H.positive (wd_pos z) hl
    (by positivity : 0 ≤ bufferZ z*x^(1-1/8:ℝ)) (H.averaged G L hb hk hm hq) h).trans ?_
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (rim_count S hx (wd_pos z) hl
    G.width_large) (lv_pos z).le)).trans (G.tail_loss H.positive H.order)

lemma dyadic (L : Origin ρ e ι f w B P) (hb : Barrier A K) (hk : 0 < K)
    (hm : 0 < m) (ha : 1 ≤ degree w m) (hq : (q:ℝ) ≤ levels z^2) (b : ℕ) :
    ‖∑ r ∈ slice (primes (bufferZ z*x)) (ratioAt x) 1, term f w m P q b r‖ ≤
      x / levels z^79 := by
  have hx := G.xp
  have hq' := lv_pos z
  have ha' := sub_nonneg.mpr ha
  have he := H.pwr ha' (by linarith [H.height])
  have h := power_sum (s:=ratioAt x) (S:=primes (bufferZ z*x))
    (w:=raw f w m P q b x) (D:=x/levels z^80) (by positivity) hq'.le ha' he
    (fun a hl _ => H.part G L hb hk hm ha hq a hl)
  simpa only [unweight hx,show levels z * (x / levels z^80) = x / levels z^79 by
    field_simp] using h

end Project
end GLPrime.Swell
end
end

-- Swell.Prefix
section
/-! Dyadic decomposition with an additive allowance for the short initial segment. -/
noncomputable section
open NumberField Finset CurveBSD.BSD P7
open scoped Matrix Classical
namespace GLPrime.Swell
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
variable {e : E →+* ℚ_[p]} {B C m k q n : ℕ} [NeZero q] {ρ : GQ →* M₂ ℚ_[p]}
variable (v : LocalBase e) [Places E] (a : Primitive ρ m) (T : Witness ρ B C m k q)

open Graph Real
variable {w P b t : ℕ} {x X z A K : ℝ}
variable {ι : E →+* ℂ} {f : ℕ → ℂ}

lemma shell (G : Window z n) :
    slice (primes (bufferZ z*n)) (ratioAt n) 1 =
      primes n \ primes (↑(n/2:ℕ)) := by
  ext r
  rw [slice,mem_filter,mem_primes,mem_sdiff,mem_primes,mem_primes,ratioAt,
    one_le_div (size_pos r),div_lt_iff₀ (size_pos r),not_le]
  have he : (n:ℝ) < 2*size r ↔ (↑(n/2:ℕ):ℝ) < size r := by
    unfold size
    rw [Nat.cast_lt]
    have h : (n:ℝ) < 2*(r.val:ℝ) ↔ n < 2*r.val := by norm_cast
    rw [h];omega
  rw [he]
  exact and_iff_right_of_imp fun h => h.1.trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) G.b_one)

structure TopWindow (z X : ℝ) : Prop extends Window z X where
  index : log X = z^384

namespace TopWindow
variable (G : TopWindow z X)
include G

lemma sub (hl : X / levels z^50 ≤ x) (hu : x ≤ X) : Window z x := by
  have hq := lv_pos z
  have hx := (div_pos G.xp (pow_pos hq 50)).trans_le hl
  refine ⟨G.toTall,hx,?_,(log_le_log hx hu).trans G.upper⟩
  have h := log_le_log (div_pos G.xp (pow_pos hq 50)) hl
  rw [log_div G.xp.ne' (pow_pos hq _).ne',log_pow,lv_log,G.index] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith [G.step (show 100 ≤ z by linarith [G.large]) 128 384]

lemma tail (hx : x ≤ X / levels z^50) : x * levels z ≤ X / levels z^30 := by
  have hq := lv_pos z
  have hX := G.xp
  refine (mul_le_mul_of_nonneg_right hx hq.le).trans ?_
  field_simp
  exact one_le_pow₀ G.l_one

lemma finish (hx : x ≤ X) : 2*x/levels z^79 + X/levels z^30 ≤ X/levels z^12 := by
  have hq := lv_pos z
  have hX := G.xp
  have hlo : 2 ≤ levels z ^ 49 := (G.ge.trans G.level).trans
    (le_self_pow₀ G.l_one (by decide : 49 ≠ 0))
  have h₁ : 2*x/levels z^79 ≤ X/levels z^30 := by
    field_simp
    linarith [mul_le_mul_of_nonneg_left hlo hX.le]
  have h₂ : 2*(X/levels z^30) ≤ X/levels z^12 := by
    field_simp
    exact (G.ge.trans G.level).trans (le_self_pow₀ G.l_one (by decide))
  linarith
end TopWindow

variable {v : LocalBase e}
namespace Project
variable (H : Project v ι B P w m t z A K) (G : TopWindow z X)
include H G

omit [NeZero q] in
lemma easy (L : Origin ρ e ι f w B P) (hn : (n:ℝ) ≤ X) :
    ‖∑ r ∈ primes n, term f w m P q b r‖ ≤ n * levels z := by
  have h : ∀ r ∈ primes n, ‖term f w m P q b r‖ ≤ levels z := by
    intro r hr
    have h₁ := H.capacity.sym
    push_cast at h₁
    have h₂ := (log_le_log (size_pos r) ((mem_primes.mp hr).trans hn)).trans G.upper
    exact (term_bound L r).trans ((mul_le_mul h₁ h₂ (log_pos (one_lt_size r)).le H.pos.le).trans
      (by rw [← pow_succ'];exact H.slow _ _))
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ h).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_primes (Nat.cast_nonneg _)) (lv_pos _).le

lemma partial_bound (L : Origin ρ e ι f w B P) (hb : Barrier A K) (hk : 0 < K)
    (hm : 0 < m) (ha : 1 ≤ degree w m) (hq : (q:ℝ) ≤ levels z^2)
    (b n : ℕ) (hn : (n:ℝ) ≤ X) :
    ‖∑ r ∈ primes n, term f w m P q b r‖ ≤ X / levels z^12 := by
  have hq' := lv_pos z
  refine le_trans ?_ (G.finish hn)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hs : (n:ℝ) ≤ X / levels z ^ 50
    · exact ((H.easy G L hn).trans (G.tail hs)).trans (le_add_of_nonneg_left (by positivity))
    have U := G.sub (le_of_not_ge hs) hn
    have h₀ : 0 < n := Nat.cast_pos.mp U.xp
    have h₁ : n/2 < n := Nat.div_lt_self h₀ (by decide)
    have h₂ : 2*(↑(n/2:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n 2
    have h₃ : primes (↑(n/2:ℕ)) ⊆ primes n := fun _ hr =>
      mem_primes.mpr ((mem_primes.mp hr).trans (Nat.cast_le.mpr h₁.le))
    have h₄ := H.dyadic U L hb hk hm ha hq b
    rw [shell U] at h₄
    have h₅ := ih (n/2) h₁ ((Nat.cast_le.mpr h₁.le).trans hn)
    rw [← sum_sdiff h₃]
    refine (norm_add_le ..).trans ((add_le_add h₄ h₅).trans ?_)
    rw [← add_assoc,← add_div]
    exact add_le_add_left (div_le_div_of_nonneg_right (by linarith only [h₂])
      (pow_nonneg hq'.le 79)) _

end Project

end GLPrime.Swell
end
end

-- Swell.Schedule
section
/-! Choosing the test order uniformly for all symmetric powers up to the square of log log X. -/
noncomputable section
open NumberField Finset CurveBSD.BSD P7
open scoped Matrix Classical
namespace GLPrime.Swell
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
variable {e : E →+* ℚ_[p]} {B C m k q n : ℕ} [NeZero q] {ρ : GQ →* M₂ ℚ_[p]}
variable (v : LocalBase e) [Places E] (a : Primitive ρ m) (T : Witness ρ B C m k q)

open Real Filter Arch
variable {w P D : ℕ} {z X Y A K : ℝ} {ι : E →+* ℂ}

lemma choose_order (hY : 2048 ≤ Y) (hs : Y^20 ≤ z)
    (hD : (D:ℝ) ≤ Y) (hw : (w:ℝ) ≤ Y) (hm : (m:ℝ) ≤ Y^2) :
    ∃ t : ℕ, (dim m (2*t):ℝ) ≤ z ∧ 8+degree w m ≤ z ∧
      chargeT t ≤ z ∧ 8 ≤ slope D w m * t := by
  have hp : 0 < Y := by linarith
  have h₁ : 1 ≤ Y := by linarith
  have h₂ : 2 ≤ Y := by linarith
  have h₀ := Major.unit Y
  have hd : Major Y (D:ℝ) 1 := .small (Nat.cast_nonneg _) hD
  have hw' : Major Y (((w-1:ℕ):ℝ)/2) 1 :=
    .small (by positivity) ((div_le_self (Nat.cast_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans
      ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans hw))
  have hm' : Major Y (m:ℝ) 2 := ⟨Nat.cast_nonneg _,by simpa using hm⟩
  have he : Major Y (degree w m) 3 := hw'.mul hm' hp
  have hr : Major Y (rank m:ℝ) 6 := by
    rw [rank,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    exact (hm'.add h₀ h₂).pow 2 hp
  let u := (rank m:ℝ) * D * (degree w m + 1) + 1
  have hu : Major Y u 12 :=
    (((hr.mul hd hp).mul (he.add h₀ h₂) hp).add h₀ h₂).weaken h₁ (by decide)
  have hp' : 0 < u := by have := he.nonneg;unfold u;positivity
  let t := ⌈2048*u⌉₊
  have h₃ : Major Y 2048 1 := .small (by norm_num) hY
  have ht : Major Y (t:ℝ) 14 :=
    (((h₃.mul hu hp).add h₀ h₂).sub (Nat.cast_nonneg t)
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2048*u)).le)
  have h₄ : Major Y 2 1 := .small (by norm_num) h₂
  have h₅ : Major Y 8 1 := .small (by norm_num) (by linarith)
  have h₆ : Major Y 32 1 := .small (by norm_num) (by linarith)
  refine ⟨t,?_,((h₅.add he h₂).natural h₁ 20).trans hs,?_,?_⟩
  · rw [dim,Nat.cast_add,Nat.cast_add (m:=2*t),Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    exact ((hr.add ((h₄.mul ht hp).add h₀ h₂) h₂).natural h₁ 20).trans hs
  · exact (((h₆.mul ht hp).add h₅ h₂).natural h₁ 20).trans hs
  · change 8 ≤ 1/(256*u)*(t:ℝ)
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    exact le_trans (by ring_nf;exact le_rfl) (Nat.le_ceil (2048*u))

def parameter (X : ℝ) := log X ^ (1/384:ℝ)

lemma parameter_top : Tendsto parameter atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/384)).comp tendsto_log_atTop

lemma top_window : ∀ᶠ X : ℝ in atTop, TopWindow (parameter X) X := by
  filter_upwards [eventually_gt_atTop 1,parameter_top.eventually_ge_atTop 1024] with X hx he
  have hp := log_pos hx
  have h : log X = parameter X ^ 384 := by
    rw [parameter,← rpow_mul_natCast hp.le]
    norm_num
  exact ⟨⟨⟨he⟩,zero_lt_one.trans hx,by linarith,h.le⟩,h⟩

lemma eventually_setting (ho : 2 < p) (ι : E →+* ℂ) (B P : ℕ) (A K : ℝ) :
    ∀ᶠ X : ℝ in atTop, Setting v ι B P (parameter X) A K := by
  refine parameter_top.eventually (p:=fun z => Setting v ι B P z A K) ?_
  filter_upwards [eventually_ge_atTop 1024,eventually_ge_atTop (deg E:ℝ),
    eventually_ge_atTop (v.radix.q:ℝ),eventually_ge_atTop (v.d:ℝ),eventually_ge_atTop (B:ℝ),
    eventually_ge_atTop (P:ℝ),eventually_ge_atTop (v.radix.balancer.C^2),
    eventually_ge_atTop moment,eventually_ge_atTop ‖(Arch.coords E).toContinuousLinearMap‖,
    eventually_ge_atTop ‖(Arch.coords E).symm.toContinuousLinearMap‖,
    eventually_ge_atTop ((∑ i, ‖embed (intBasis E i)‖) + 1),eventually_ge_atTop (apron E),
    eventually_ge_atTop (sizeFactor v ι),eventually_ge_atTop A,eventually_ge_atTop K]
    with z h a b c d f g l i j k r s t u
  exact ⟨⟨h⟩,ho,a,b,c,d,f,g,l,i,j,k,r,s,t,u⟩

open OGP.Gain.Pairs
lemma eventually_project (ho : 2 < p) (ι : E →+* ℂ) (B P w : ℕ) (A K : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ m : ℕ, (m:ℝ) ≤ center X ^ 2 →
      ∃ t : ℕ, Project v ι B P w m t (parameter X) A K := by
  filter_upwards [eventually_setting v ho ι B P A K,center_top.eventually_ge_atTop 2048,
    center_top.eventually_ge_atTop (deg E),center_top.eventually_ge_atTop w,
    tendsto_log_atTop.eventually (log_power_small (by norm_num : (0:ℝ)<1/384) 20)]
    with X h hY hD hw hs m hm
  obtain ⟨t,c,d,e,g⟩ := choose_order hY hs hD hw hm
  exact ⟨t,h,c,d,e,g⟩

end GLPrime.Swell
end
end

-- Swell.Recover
section
/-! Passing from the prime subtype to residue-class sums over natural numbers. -/
noncomputable section
open NumberField Finset CurveBSD.BSD P7
open scoped Matrix Classical
namespace GLPrime.Swell
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
variable {e : E →+* ℚ_[p]} {B C m k q n : ℕ} [NeZero q] {ρ : GQ →* M₂ ℚ_[p]}
variable (v : LocalBase e) [Places E] (a : Primitive ρ m) (T : Witness ρ B C m k q)

open Real Graph Filter Law.Trunc OGP.Gain.Pairs
variable {w P b t : ℕ} {X A K : ℝ} {ι : E →+* ℂ} {f : ℕ → ℂ}

lemma level_eq (hx : 1 < X) : levels (parameter X) = limitQ X := by
  rw [levels,parameter,← Real.rpow_mul_natCast (log_pos hx).le,
    show (1/384:ℝ)*(↑(128:ℕ))=1/3 by norm_num]
  rfl

lemma deg_large (hw : 2 ≤ w) (hm : 2 ≤ m) : 1 ≤ degree w m := by
  have h₁ : 1 ≤ ((w-1:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ w - 1)
  have h₂ : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  unfold degree
  nlinarith

omit [NeZero q] in
lemma term_eq (r : Nat.Primes) :
    term f w m P q b r =
      Riesz.select (P+q+1) q b (Riesz.values w f m) r.val := by
  have h : r ∈ omitted P q ↔ r.val ≤ P+q := by
    rw [omitted,mem_primes,← Nat.cast_add];exact Nat.cast_le
  rw [term,masked,degree_eq,Complex.ofReal_pow,Riesz.select]
  by_cases hi : r ∈ omitted P q
  · have he : ¬(P+q+1 ≤ r.val) := by have := h.mp hi;omega
    simp [hi,he]
  have he : P+q+1 ≤ r.val := by have := mt h.mpr hi;omega
  by_cases hr : r.val % q = b
  · simp [hi,he,r.prop,hr,Riesz.values,Graph.size,mul_div_assoc]
  · simp [hi,hr]

omit [NeZero q] in
lemma sum_eq (n : ℕ) :
    (∑ r ∈ primes n, term f w m P q b r) =
      ∑ r ∈ range (n+1), Riesz.select (P+q+1) q b (Riesz.values w f m) r := by
  let S := (range (n+1)).filter Nat.Prime
  let g := Riesz.select (P+q+1) q b (Riesz.values w f m)
  have he : ∑ r ∈ S, g r = ∑ r ∈ range (n+1), g r := by
    refine sum_subset (filter_subset ..) ?_
    intro r hr hs
    have h : ¬r.Prime := fun h => hs (mem_filter.mpr ⟨hr,h⟩)
    simp [g,Riesz.select,h]
  rw [← he]
  refine sum_bij (fun r _ => r.val) ?_ (fun r _ i _ hh => Subtype.ext hh) ?_
    (fun r _ => term_eq r)
  · intro r hr
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.cast_le.mp
      (mem_primes.mp hr))),r.prop⟩
  · intro r hr
    obtain ⟨h,g⟩ := mem_filter.mp hr
    exact ⟨⟨r,g⟩,mem_primes.mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp h))),rfl⟩

def UniformSums (P w : ℕ) (f : ℕ → ℂ) :=
  ∀ᶠ X : ℝ in atTop, ∀ m : ℕ, 2 ≤ m → (m:ℝ) ≤ center X^2 →
    ∀ q : ℕ, 0 < q → (q:ℝ) ≤ limitQ X ^ 2 → ∀ b n : ℕ, (n:ℝ) ≤ X →
      ‖∑ r ∈ range (n+1), Riesz.select (P+q+1) q b (Riesz.values w f m) r‖ ≤ X/limitQ X^12

include v in
theorem uniform_sums (L : Origin ρ e ι f w B P) (hw : 2 ≤ w) : UniformSums P w f := by
  obtain ⟨A,K,_,hk,hb⟩ := barrier
  filter_upwards [top_window,eventually_project v L.odd ι B P w A K]
    with X G h m hm hu q hq hq' b n hn
  obtain ⟨t,H⟩ := h m hu
  let _ : NeZero q := ⟨hq.ne'⟩
  have he := level_eq (X:=X) (by linarith [G.z_x,G.large])
  rw [← he] at hq' ⊢
  rw [← sum_eq]
  exact H.partial_bound G L hb hk (by omega) (deg_large hw hm) hq' b n hn

end GLPrime.Swell
end
end

-- Swell.Packets
section
/-! Projection from the variable progression estimate and recovery of symmetric prime packets. -/
noncomputable section
open Real
namespace GLPrime.Swell

open Finset Filter OGP HolShift GLPrime.Line GLPrime.Riesz GLPrime.Law.Trunc
open GLPrime.Local GLPrime.Fiber GLPrime.Circle
open CurveBSD.BSD
open scoped Classical
variable {N k P q m : ℕ} {X : ℝ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {ζ : ℂ → ℂ} {θ : ℕ → ℝ}

lemma cutoff (hx : Setup X) (hp : (P:ℝ) ≤ limitQ X)
    (hq : (q:ℝ) ≤ limitQ X^2) :
    ((P+q+1:ℕ):ℝ) ≤ limitQ X ^ 3 := by
  push_cast
  have hl : limitQ X + 1 ≤ limitQ X ^ 2 := by nlinarith [hx.big]
  have he := mul_le_mul_of_nonneg_left (by linarith [hx.big] : 2 ≤ limitQ X)
    (sq_nonneg (limitQ X))
  rw [pow_succ]
  linarith

lemma restore_cost (hx : Setup X) (hs : 100 ≤ scale X) (hP : (P:ℝ) ≤ limitQ X ^ 3) :
    (P:ℝ)*limitQ X + X/limitQ X^12 ≤ X/limitQ X^8 := by
  have h₁ := range_size hx hs
  have h₂ : (P:ℝ)*limitQ X ≤ X/limitQ X^12 := by
    rw [le_div_iff₀ (pow_pos (q_pos X) _)]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hP (q_pos X).le) (pow_nonneg (q_pos X).le 12)).trans ?_
    rw [← pow_succ,← pow_add]
    exact h₁
  have h₃ : 2 ≤ limitQ X ^ 4 := le_trans (by linarith [hx.big])
    (le_self_pow₀ hx.lo (by decide : 4 ≠ 0))
  have h₄ : 2 * (X/limitQ X ^ 12) ≤ X/limitQ X ^ 8 := by
    have := q_pos X
    have := zero_lt_one.trans hx.large
    field_simp
    exact h₃
  linarith only [h₂,h₄]

lemma UniformSums.project (h : UniformSums P k a) (hN : 0 < N) (hl : N < P)
    (hw : Related P N 2 (values k a) θ) : Remaining 2 N θ := by
  have he : Tendsto limitQ atTop atTop := Real.tendsto_exp_atTop.comp scale_top
  filter_upwards [setup,GLPrime.Law.Trunc.ready,h,scale_top.eventually_ge_atTop 100,
    he.eventually_ge_atTop P] with X hx hy hh hs ht m hm hb q hq hq' u _ n hn
  obtain ⟨ω,ho,hp,he⟩ := hw m hm
  have hm' : (m:ℝ) ≤ log X := hb.trans hy.yL
  have hQ := q_pos X
  have ht' : (N:ℝ) ≤ limitQ X := (Nat.cast_le.mpr hl.le).trans ht
  have h₁ : ((q*N:ℕ):ℝ) ≤ limitQ X ^ 2 := by
    rw [Nat.cast_mul,sq]
    exact mul_le_mul hq' ht' (by positivity) hQ.le
  have hn' : (n:ℝ) ≤ X := (Nat.le_floor_iff hy.base.pos.le).mp hn
  have h₂ : 0 ≤ X/limitQ X ^ 8 := div_nonneg hy.base.pos.le (pow_nonneg hQ.le _)
  refine (split_bound (ω:=ω) (mul_pos hq hN) (dvd_mul_right q N) h₂
    (fun p h => ho _ (mem_filter.mp h).2.1 (mem_filter.mp h).2.2)
    (hp _ (dvd_mul_left N q)) (fun b _ => ?_) u).trans ?_
  · have hl' : N < P+q*N+1 := by omega
    have h₃ : Riesz.Law (P+q*N+1) N θ m ω (values k a m) :=
      fun p hp hn h => he p hp hn (by omega)
    have h₄ := restore (b:=b) (q:=q*N) hx hm' ho hl' hN h₃ hn'
    have ha := hh m hm hb (q*N) (mul_pos hq hN) h₁ b n hn'
    exact (norm_le_norm_sub_add _ _).trans
      ((add_le_add h₄ ha).trans (restore_cost hx hs (cutoff hx ht h₁)))
  · refine (mul_le_mul_of_nonneg_right h₁ h₂).trans_eq ?_
    field_simp

open GLPrime.Lie GLPrime.Harmonic New GLPrime.PlaceTheory
local instance {k : ℕ} {a : ℕ → ℂ} (M : Model k a) : Fact M.ℓ.Prime := M.prime
theorem progressions (hf : Form N k χ a) (hn : ¬HasCM a)
    (ht : Angles k χ a ζ θ) : Remaining 2 N θ := by
  obtain ⟨M,hP⟩ := model hf hn
  let _ : Places M.T.E := Places.canonical M.T.E
  obtain ⟨v⟩ := localBase M.T.localMap
  have hu := uniform_sums v (fromModel M) hf.weight
  exact hu.project hf.level hP (related hf ht M.P 2)

end GLPrime.Swell
end
end

-- Swell.Conclusions
section
/-! Full range of symmetric degrees for the two angular applications. -/
noncomputable section
open Real
namespace GLPrime.Swell

open Filter GLPrime.Circle

theorem rms : RMSInput := by
  intro N k χ a hf hn ζ θ ht
  obtain ⟨X₀,hX⟩ := eventually_atTop.1 (Circle.large.and (total_bound.and (rest_eventually.and
    ((progressions hf hn ht).short.and
      (Eisen.Coeff.all_four_rms (New.zeros_on_line New.grh) hf hn ht)))))
  refine ⟨400,X₀,by norm_num,?_⟩
  intro X hx g m hg hm he
  obtain ⟨h,h₁,h₂,h₃,h₄⟩ := hX X hx
  by_cases hl : m ≤ 4
  · exact h₄ g m hg hm hl
  refine Circle.combine h (h₁ N) (fun x => ?_) hg (fun i hi => h₂ N i g hi hg)
  by_cases hu : Circle.Major X (cut X) x
  · exact Or.inl (major h hu (h₃ m (by omega) he))
  exact Or.inr (minor h hu hg)

end GLPrime.Swell
end
end

end Ogp01AnglesTypicalProof
