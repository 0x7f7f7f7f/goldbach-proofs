import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.FinalModel
import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.AmpInitial
-- SPDX-License-Identifier: Apache-2.0

/- CoreFrame -/
/- A common scale for the two balanced variables. The elementary
losses are kept much smaller than the saving in the three squares. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Topology
open scoped BigOperators Classical

def rank : ℕ := 200000000000000000000

structure Frame (a : ℤ) where
  Y : ℝ
  r : ℝ
  z : ℕ
  C : ℝ
  ne : a ≠ 0
  size : |(a:ℝ)| ≤ r
  power : r^rank = Y
  scale : FreeNumerator.Scale Y r
  zlo : r^30000000 ≤ z
  zhi : (z:ℝ) ≤ r^40000000
  grh : LambdaAP C
  const_le : C ≤ r

namespace Frame
variable {a : ℤ} (A : Frame a)

def middle (M : ℝ) := A.r^(rank-100) ≤ M ∧ M ≤ A.r^(rank+100)
def level (M : ℝ) := A.r^(rank-50) ≤ M ∧ M ≤ A.r^(rank+50)
def loss := A.r^10
def width := A.r^1000
def limit := A.r^(2*rank-2000)

lemma one : 1 ≤ A.r := A.scale.one
lemma pos : 0 < A.r := A.scale.pos
lemma big : 64 ≤ A.r := le_trans (by norm_num) A.scale.large
lemma two : 2 ≤ A.r := le_trans (by norm_num) A.big
lemma yp : 0 < A.Y := A.scale.xpos
lemma y1 : 1 ≤ A.Y := A.scale.xone
lemma base : A.r ≤ A.Y := by
  rw [← A.power]
  exact le_self_pow₀ A.one (by decide)
lemma zbase : A.r ≤ A.z := (le_self_pow₀ A.one (by decide : (30000000:ℕ) ≠ 0)).trans A.zlo
lemma z64 : 64 ≤ A.z := by exact_mod_cast A.big.trans A.zbase
lemma zp : 0 < A.z := lt_of_lt_of_le (by decide) A.z64
lemma zreal : (0:ℝ) < A.z := Nat.cast_pos.mpr A.zp
lemma z1 : (1:ℝ) ≤ A.z := A.one.trans A.zbase
lemma dpos : 0 < cutoff A.z := pow_pos A.zp _
lemma spos : 0 < start A.z := pow_pos A.zp _
lemma dsmall : cutoff A.z < start A.z :=
  pow_lt_pow_right₀ (lt_of_lt_of_le (by decide : 1 < 64) A.z64) (by decide)
lemma start2 : 2 ≤ start A.z :=
  le_trans (le_trans (by decide : 2 ≤ 64) A.z64) (le_self_pow₀ A.zp (by decide))
lemma loss1 : 1 ≤ A.loss := one_le_pow₀ A.one
lemma lp : 0 < A.loss := zero_lt_one.trans_le A.loss1
lemma rp (i : ℕ) : 0 < A.r^i := zero_lt_one.trans_le (one_le_pow₀ A.one)
lemma wp : 0 < A.width := by unfold width; have := A.pos; positivity
lemma limpos : 0 < A.limit := by unfold limit; have := A.pos; positivity

lemma up {x : ℝ} (h : 0 ≤ x) (h' : x ≤ A.r) : Under A.r 1 x := Under.base h h'
lemma zero : Under A.r 0 1 := Under.one _
lemma first : Under A.r 1 A.r := Under.base A.pos.le le_rfl
lemma num (n : ℕ) (h : n ≤ 64) : Under A.r 1 n :=
  Under.base (Nat.cast_nonneg _) ((show (n:ℝ) ≤ 64 by exact_mod_cast h).trans A.big)
lemma twice : Under A.r 1 2 := Under.base (by norm_num) A.two
lemma pow (i : ℕ) : Under A.r i (A.r^i) := Under.self A.pos.le _
lemma mono {i j : ℕ} (h : i ≤ j) : A.r^i ≤ A.r^j := pow_le_pow_right₀ A.one h
lemma ypow : Under A.r rank A.Y := ⟨A.yp.le,A.power.ge⟩
lemma zpow : Under A.r 40000000 A.z := ⟨Nat.cast_nonneg _,A.zhi⟩
lemma cut : Under A.r 640000000000000000 (cutoff A.z) := by
  rw [cutoff,Nat.cast_pow]
  exact A.zpow.pow 16000000000
lemma start_le : (start A.z:ℝ) ≤ A.r^40000000000000000000 := by
  rw [start,Nat.cast_pow]
  exact (A.zpow.pow 1000000000000).hi

lemma le_y256 {x : ℝ} {i : ℕ} (hx : x ≤ A.r^i) (hi : i ≤ rank*256) : x ≤ A.Y^256 := by
  rw [← A.power,← pow_mul]
  exact hx.trans (A.mono hi)

lemma log256 {x : ℝ} {i : ℕ} (hx : 0 < x) (hx' : x ≤ A.r^i) (hi : i ≤ rank*256) :
    Real.log x ≤ A.r^2 := by
  refine (Real.log_le_log hx (A.le_y256 hx' hi)).trans ?_
  rw [Real.log_pow,sq]
  exact mul_le_mul (le_trans (by norm_num) A.scale.large) A.scale.log
    (Real.log_nonneg A.y1) A.pos.le

lemma divs {n i : ℕ} (h : (n:ℝ) ≤ A.r^i) (hi : i ≤ rank*256) :
    (n.divisors.card:ℝ) ≤ A.r := A.scale.tau (A.le_y256 h hi)

lemma width_log : A.r^20 ≤ A.z :=
  (A.mono (by decide : 20 ≤ 30000000)).trans A.zlo

lemma mid_lower {M : ℝ} (h : A.middle M) : 64 ≤ M :=
  A.big.trans ((le_self_pow₀ A.one (by decide : rank-100 ≠ 0)).trans h.1)
lemma mid_pos {M : ℝ} (h : A.middle M) : 0 < M := (by norm_num : (0:ℝ) < 64).trans_le (A.mid_lower h)
lemma mid_top {M : ℝ} (h : A.middle M) : Under A.r (rank+100) M :=
  ⟨(A.mid_pos h).le,h.2⟩

lemma widen {M t : ℝ} (hm : A.level M) (h1 : 1 ≤ t) (h2 : t ≤ 64) : A.middle (t*M) := by
  have hp := A.pos
  have hm0 : 0 < M := zero_lt_one.trans_le ((one_le_pow₀ A.one).trans hm.1)
  refine ⟨(A.mono (by decide : rank-100 ≤ rank-50)).trans
    (hm.1.trans (le_mul_of_one_le_left hm0.le h1)),?_⟩
  have hu : Under A.r (rank+50) M := ⟨hm0.le,hm.2⟩
  exact (((A.up (zero_le_one.trans h1) (h2.trans A.big)).mul hu).mono A.one
    (by decide : _ ≤ rank+100)).hi

lemma of_level {M : ℝ} (hm : A.level M) : A.middle M := by
  simpa only [one_mul] using A.widen hm (le_refl 1) (by norm_num)

lemma balanced {M : ℝ} (h : A.middle M) :
    Complements.Amplification.balanced A.Y A.width M := by
  have hp := A.pos
  rw [Complements.Amplification.balanced,width,← pow_mul,div_le_iff₀ (by positivity),← A.power]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right h.1 (by positivity))
    rw [← pow_add]
    exact A.mono (by decide)
  · rw [← pow_add]
    exact h.2.trans (A.mono (by decide))

end Frame
end Conjectures.Goldbach.Maynard11over21.Single
end

/- CoreDyad -/
/- Working on a real dyad with natural endpoints. The auxiliary
prime depends only on the dyad in the first variable. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset
open scoped BigOperators Classical

def botI (M : ℝ) := ⌊M⌋₊+1
def topI (M : ℝ) := ⌊2*M⌋₊

lemma as_Icc (M : ℝ) : dyadicIoc M = Icc (botI M) (topI M) := by
  ext n
  simp only [dyadicIoc,topI,botI,mem_Ioc,mem_Icc,Nat.lt_iff_add_one_le]

lemma in_dyad {M : ℝ} (h : 0 ≤ M) {n : ℕ} :
    n ∈ dyadicIoc M ↔ M < n ∧ (n:ℝ) ≤ 2*M := by
  rw [dyadicIoc,mem_Ioc,Nat.floor_lt h,Nat.le_floor_iff (by positivity)]

lemma botI_pos (M : ℝ) : 0 < botI M := Nat.succ_pos _
lemma topI_le {M : ℝ} (h : 0 ≤ M) : (topI M:ℝ) ≤ 2*M := Nat.floor_le (by positivity)
lemma botI_gt (M : ℝ) : M < (botI M:ℝ) := by
  simpa only [botI,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one M

lemma botI_le {M : ℝ} (h : 1 ≤ M) : botI M ≤ topI M := by
  have hh := Nat.floor_le (zero_le_one.trans h)
  exact Nat.le_floor (by unfold botI;push_cast;linarith)

lemma dyad_card (M : ℝ) : (dyadicIoc M).card ≤ topI M := by
  rw [dyadicIoc,Nat.card_Ioc]
  exact Nat.sub_le _ _

structure FieldSize (M : ℝ) (p : ℕ) : Prop where
  prime : p.Prime
  left : 8*topI M ≤ p
  right : p ≤ 64*topI M
  big : 10*M < p
  small : (p:ℝ) < 20000*M

lemma field_prime {M : ℝ} (hm : 1 ≤ M) : ∃ p, FieldSize M p := by
  have ht : 0 < topI M := (botI_pos M).trans_le (botI_le hm)
  obtain ⟨p,hp,h1,h2⟩ := Nat.exists_prime_lt_and_le_two_mul (16*topI M) (by positivity)
  have h3 : M < (topI M:ℝ) := (botI_gt M).trans_le (Nat.cast_le.mpr (botI_le hm))
  have h4 := topI_le (zero_le_one.trans hm)
  refine ⟨p,hp,by omega,by omega,?_,?_⟩
  · have h : 16*(topI M:ℝ) < p := by exact_mod_cast h1
    linarith
  · have h : (p:ℝ) ≤ 2*(16*(topI M:ℝ)) := by exact_mod_cast h2
    linarith

namespace Frame
variable {a : ℤ} (A : Frame a) {M : ℝ} {n p : ℕ}

lemma mid1 (h : A.middle M) : 1 ≤ M := le_trans (by norm_num) (A.mid_lower h)
lemma upper (h : A.middle M) : Under A.r (rank+101) (topI M) :=
  ⟨Nat.cast_nonneg _,(topI_le (A.mid_pos h).le).trans (A.twice.mul (A.mid_top h)).hi⟩

lemma mid_start (h : A.middle M) : start A.z ≤ botI M := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  exact A.start_le.trans ((A.mono (by decide : 40000000000000000000 ≤ rank-100)).trans
    (h.1.trans (botI_gt M).le))

lemma field_size (h : A.middle M) (hp : FieldSize M p) : Under A.r (rank+102) p := by
  have ht : Under A.r 1 64 := Under.base (by norm_num) A.big
  have hu := (ht.mul (A.upper h)).hi
  exact ⟨Nat.cast_nonneg _,(show (p:ℝ) ≤ 64*topI M by exact_mod_cast hp.right).trans hu⟩

lemma mid_card (h : A.middle M) : Under A.r (rank+101) (dyadicIoc M).card :=
  ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr (dyad_card M)).trans (A.upper h).hi⟩

lemma in_mid (h : A.middle M) (hn : n ∈ dyadicIoc M) :
    A.r^(rank-100) ≤ n ∧ Under A.r (rank+101) n := by
  have h₁ := ((in_dyad (A.mid_pos h).le).mp hn).1
  exact ⟨h.1.trans h₁.le,Nat.cast_nonneg _,(Nat.cast_le.mpr
    (mem_Icc.mp (as_Icc M ▸ hn)).2).trans (A.upper h).hi⟩

lemma mid_nat (h : A.middle M) (hn : n ∈ dyadicIoc M) : 0 < n :=
  Nat.cast_pos (α:=ℝ) |>.mp ((A.mid_pos h).trans ((in_dyad (A.mid_pos h).le).mp hn).1)

lemma prime_top (_h : A.middle M) (hp : FieldSize M p) : (topI M:ℝ) ≤ p :=
  Nat.cast_le.mpr (by have := hp.left;omega)

lemma dyadic_divisor (h : A.middle M) (hn : n ∈ dyadicIoc M) : (n.divisors.card:ℝ) ≤ A.r :=
  A.divs (A.in_mid h hn).2.hi (by decide)

lemma phi (n : ℕ) (hn : 0 < n) {i : ℕ} (h : (n:ℝ) ≤ A.r^i) (hi : i ≤ rank*256) :
    (n:ℝ) ≤ n.totient * A.r := by
  have hx : (n:ℝ) ≤ n.totient * (n.divisors.card:ℝ) := by
    exact_mod_cast h5PropZhangExp_nat_le_totient_mul_divisors_card n hn
  exact hx.trans (mul_le_mul_of_nonneg_left (A.divs h hi) (Nat.cast_nonneg _))

end Frame
end Conjectures.Goldbach.Maynard11over21.Single
end

/- CoreGood -/
/- Bounds on a family, uniform in the two prime endpoints. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset
open scoped BigOperators Classical

namespace Frame
variable {a : ℤ} (A : Frame a)

structure Good (F : Family) : Prop where
  low : start A.z ≤ F.low
  order : F.low ≤ F.high
  high : (F.high:ℝ) ≤ A.r^(rank+100)
  support : ∀ b ∈ F.s, (b:ℝ) * F.high ≤ A.r^(rank+100)
  weight : ∀ b ∈ F.s, ‖F.β b‖ ≤ A.r
  rough : F.rough (cutoff A.z)
  split : F.splitAt (A.z^8000000000)

lemma small_log {n i : ℕ} (h : (n:ℝ) ≤ A.r^i) (hi : i ≤ rank*256) :
    Under A.r 2 (Real.log n) := by
  by_cases hn : n = 0
  · rw [hn,Nat.cast_zero,Real.log_zero]
    exact ⟨le_rfl,(A.pow _).lo⟩
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  exact ⟨Real.log_nonneg hn1,A.log256 (zero_lt_one.trans_le hn1) h hi⟩

lemma short (d : ℕ) : ‖sieveC (cutoff A.z) d‖ ≤ A.r^4 := by
  have h := sieveC_bound A.dpos A.pos.le (fun n hn hn' =>
    A.phi _ hn ((Nat.cast_le.mpr hn').trans A.cut.hi) (by decide)) d
  exact h.trans (A.first.mul (A.zero.add (A.small_log A.cut.hi (by decide)) A.two)).hi

lemma short_big (d : ℕ) : ‖sieveC (cutoff A.z) d‖ ≤ (A.z:ℝ)^3 :=
  (A.short d).trans ((A.mono (by decide : 4 ≤ 20)).trans (A.width_log.trans
    (le_self_pow₀ A.z1 (by decide))))

namespace Good

variable {A} {F : Family} (g : A.Good F)
include g

lemma hp : 0 < F.high := F.positive.trans_le g.order

lemma bsize {b : ℕ} (hb : b ∈ F.s) : (b:ℝ) ≤ A.r^(rank+100) :=
  (le_mul_of_one_le_right (Nat.cast_nonneg _) (show 1 ≤ (F.high:ℝ) by
    exact_mod_cast g.hp)).trans (g.support b hb)

lemma normMass : Under A.r 4 F.normMass := by
  let T := ⌊A.r^(rank+100)⌋₊
  have hT : 0 < T := Nat.floor_pos.mpr (one_le_pow₀ A.one)
  have h0 := A.pos
  have ht : (T:ℝ) ≤ A.r^(rank+100) := Nat.floor_le (by positivity)
  have hs : F.s ⊆ Icc 1 T := fun b hb =>
    mem_Icc.mpr ⟨F.pos b hb,Nat.le_floor (g.bsize hb)⟩
  have hh := harmonic_short hT (le_refl T)
  refine ⟨F.normMass_nonneg,?_⟩
  calc
    F.normMass ≤ ∑ b ∈ F.s, A.r * (b:ℝ)⁻¹ := by
      refine sum_le_sum fun b hb => ?_
      rw [norm_div,Complex.norm_natCast,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (g.weight _ hb) (by positivity)
    _ ≤ A.r * (1+Real.log T) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hs
        (fun _ _ _ => by positivity)).trans hh) h0.le
    _ ≤ _ := (A.first.mul (A.zero.add (A.small_log ht (by decide)) A.two)).hi

lemma mass : F.mass * (F.high:ℝ) ≤ A.r^(rank+104) := by
  have h0 := A.pos
  refine le_trans ?_ (g.normMass.mul (A.pow (rank+100))).hi
  rw [Family.mass,Family.normMass,sum_mul,sum_mul]
  refine sum_le_sum fun b hb => ?_
  have hp := F.pos b hb
  rw [norm_div,Complex.norm_natCast,div_mul_eq_mul_div,le_div_iff₀ (by positivity),
    mul_assoc,mul_comm (F.high:ℝ)]
  exact mul_le_mul_of_nonneg_left (g.support b hb) (norm_nonneg _)

lemma norm_le : F.normMass ≤ (A.z:ℝ)^2 :=
  g.normMass.hi.trans ((A.mono (by decide : 4 ≤ 20)).trans
    (A.width_log.trans (le_self_pow₀ A.z1 (by decide))))

lemma mass_le {M : ℝ} {p : ℕ} (h : A.middle M) (hp : FieldSize M p) :
    F.mass * F.high ≤ (A.z:ℝ)^2 * p := by
  have hl := h.1.trans ((botI_gt M).le.trans
    ((Nat.cast_le.mpr (botI_le (A.mid1 h))).trans (A.prime_top h hp)))
  have h₁ := A.zlo.trans (le_self_pow₀ A.z1 (by decide : (2:ℕ) ≠ 0))
  refine g.mass.trans (le_trans ?_ (mul_le_mul h₁ hl (A.pow _).lo (by positivity)))
  rw [← pow_add]
  exact A.mono (by decide)

lemma primes_le {n : ℕ} (hn : (n:ℝ) ≤ A.r^(rank+101)) : ‖F.primes n‖ ≤ A.r^4 := by
  have hu : (n+1:ℕ) ≤ ⌊A.r^(rank+102)⌋₊ := by
    have hh : Under A.r (rank+101) n := ⟨Nat.cast_nonneg _,hn⟩
    exact Nat.le_floor (by rw [Nat.cast_add,Nat.cast_one];exact (hh.add A.zero A.two).hi)
  have h0 := A.pos
  have ht : (↑⌊A.r^(rank+102)⌋₊:ℝ) ≤ A.r^(rank+102) := Nat.floor_le (by positivity)
  have hd := A.up (Nat.cast_nonneg _) (A.divs hn (by decide))
  exact (F.primes_bound (Nat.zero_lt_of_lt hu) A.pos g.weight (Nat.le_of_succ_le hu)).trans
    (hd.mul (A.first.mul (A.small_log ht (by decide)))).hi

lemma smooth_le {n : ℕ} (hn : (n:ℝ) ≤ A.r^(rank+101)) :
    ‖F.smooth (cutoff A.z) n‖ ≤ A.r^9 := by
  have hd := A.up (Nat.cast_nonneg _) (A.divs hn (by decide))
  exact (F.smooth_bound A.short).trans (g.normMass.mul (hd.mul (A.pow 4))).hi

lemma rem_le {n : ℕ} (hn : (n:ℝ) ≤ A.r^(rank+101)) :
    ‖F.rem (cutoff A.z) n‖ ≤ A.loss := by
  have h1 : Under A.r 4 ‖F.primes n‖ := ⟨norm_nonneg _,g.primes_le hn⟩
  have h2 : Under A.r 9 ‖F.smooth (cutoff A.z) n‖ := ⟨norm_nonneg _,g.smooth_le hn⟩
  exact (norm_sub_le _ _).trans (h1.add h2 A.two).hi

end Good
end Frame
end Conjectures.Goldbach.Maynard11over21.Single
end

/- CoreRange -/
/- All cutoffs in the two uniformity tests, at the scale of the
original product. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Sampling.Arc Sampling.Cubes
open scoped BigOperators Classical

def cubicRate : ℝ := 28/10000000000000
def productRate : ℝ := 2/100000000000000000

namespace Frame
variable {a : ℤ} (A : Frame a) {M : ℝ} {p : ℕ}

lemma y_power (t : ℝ) : A.Y^t = A.r^((rank:ℝ)*t) := by
  rw [Real.rpow_mul A.pos.le,Real.rpow_natCast,A.power]

lemma x_power (t : ℝ) : (A.Y^2)^t = A.r^((rank:ℝ)*(2*t)) := by
  rw [← Real.rpow_two,← Real.rpow_mul A.yp.le,A.y_power]

lemma cube_le : 1/(A.z:ℝ)^100 ≤ A.Y^(-cubicRate) := by
  rw [Real.rpow_neg A.yp.le,← one_div,A.y_power,
    show (rank:ℝ)*cubicRate = ((560000000:ℕ):ℝ) by norm_num [rank,cubicRate],
    Real.rpow_natCast]
  have := A.pos
  refine one_div_le_one_div_of_le (by positivity) (le_trans ?_
    (pow_le_pow_left₀ (A.pow _).lo A.zlo 100))
  rw [← pow_mul]
  exact A.mono (by decide)

lemma product_power : A.Y^(2-productRate) = A.r^(2*rank-4000) := by
  rw [A.y_power,show (rank:ℝ)*(2-productRate) = ((2*rank-4000:ℕ):ℝ) by
    norm_num [rank,productRate],Real.rpow_natCast]

lemma fee_le {n i : ℕ} (h : (n:ℝ) ≤ A.r^i) (hi : i ≤ rank*256) :
    Under A.r 5 (fee n) :=
  A.zero.add (A.twice.mul (A.zero.add (A.small_log h hi) A.two)) A.two

lemma depth_le {U : ℕ} (hu : 0 < U) (h : (U:ℝ) ≤ A.r^(rank+101)) :
    Under A.r 4 (depth U) := by
  have hp : (2:ℝ)^(Nat.log 2 U) ≤ U := by exact_mod_cast Nat.pow_log_le_self 2 hu.ne'
  have hl := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hl
  have h2 : (1:ℝ) ≤ Real.log 2 * 2 := by linarith [Real.log_two_gt_d9]
  have ha : (↑(Nat.log 2 U):ℝ) ≤ 2 * Real.log U := by
    refine (le_mul_of_one_le_right (Nat.cast_nonneg _) h2).trans ?_
    rw [← mul_assoc,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_right hl (by norm_num)
  have hb : Under A.r 3 (Nat.log 2 U) :=
    ⟨Nat.cast_nonneg _,ha.trans (A.twice.mul (A.small_log h (by decide))).hi⟩
  rw [depth,Nat.cast_add,Nat.cast_one]
  exact hb.add A.zero A.two

lemma toll_le (h : A.middle M) : toll (topI M) ≤ A.z := by
  have ht := A.upper h
  have hu := A.depth_le ((botI_pos M).trans_le (botI_le (A.mid1 h))) ht.hi
  have hv : (↑(topI M+1:ℕ):ℝ) ≤ A.r^(rank+102) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (ht.add A.zero A.two).hi
  have h8 : Under A.r 1 8 := Under.base (by norm_num) (le_trans (by norm_num) A.big)
  exact (((hu.mul (A.fee_le hv (by decide))).mul h8).mono A.one
    (by decide : _ ≤ 20)).hi.trans A.width_log

lemma data (h : A.middle M) (hp : FieldSize M p) {F : Family} (g : A.Good F) :
    RangeData F A.z (botI M) (topI M) p A.C := by
  have hs := A.field_size h hp
  have hg : Under A.r (rank+100) F.high := ⟨Nat.cast_nonneg _,g.high⟩
  have hh := (((A.twice.mul A.cut).mul hg).add A.twice A.two)
  refine ⟨A.z64,A.mid_start h,botI_le (A.mid1 h),hp.left,hp.right,A.grh,
    A.const_le.trans A.zbase,?_,A.toll_le h,?_,g.norm_le,
    fun b hb => (g.weight b hb).trans A.zbase,g.mass_le h hp,
    g.low.trans g.order,g.low,?_,?_,g.split,g.rough,A.short_big⟩
  · exact ((A.fee_le hs.hi (by decide)).mono A.one (by decide : _ ≤ 20)).hi.trans A.width_log
  · exact ((A.small_log (A.upper h).hi (by decide)).mono A.one (by decide : _ ≤ 20)).hi.trans A.width_log
  · exact (A.log256 (by positivity) hh.hi (by decide)).trans
      ((A.mono (by decide : 2 ≤ 20)).trans A.width_log)
  · intro n _ hn
    exact Nat.cast_le (α:=ℝ) |>.mp ((A.divs ((Nat.cast_le.mpr hn).trans hs.hi)
      (by decide)).trans A.zbase)

def lift (F : Family) (M : ℝ) (p : ℕ) :=
  liftSlice p (botI M) (topI M) A.loss (F.rem (cutoff A.z))

lemma rem_loss (h : A.middle M) {F : Family} (g : A.Good F) (n : ℕ)
    (hn : n ∈ Icc (botI M) (topI M)) :
    ‖F.rem (cutoff A.z) n‖ ≤ A.loss :=
  g.rem_le ((Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (A.upper h).hi)

lemma lift_bound (h : A.middle M) {F : Family} (g : A.Good F) [NeZero p] (x : ZMod p) :
    ‖A.lift F M p x‖ ≤ 1 := liftSlice_one A.lp (A.rem_loss h g) x

lemma lift_small (h : A.middle M) (hp : FieldSize M p) [Fact p.Prime] [NeZero p]
    {F : Family} (g : A.Good F) :
    gowersNorm 3 (A.lift F M p) ≤ A.Y^(-cubicRate) :=
  ((A.data h hp g).small A.loss1 (A.rem_loss h g)).trans A.cube_le

end Frame
end Conjectures.Goldbach.Maynard11over21.Single
end

/- CoreWeight -/
/- Bounding costs at one modulus, uniformly across a full dyad. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset
open scoped BigOperators Classical

def modset (a : ℤ) (Q : ℝ) := (dyadicIoc Q).filter (fun q => q.Coprime a.natAbs)
def total (a : ℤ) (Q : ℝ) (s t : Finset ℕ) (f g : ℕ → ℂ) :=
  ∑ q ∈ modset a Q, ‖form s t f g (apWeightC a q)‖

namespace Frame
variable {a : ℤ} (A : Frame a) {M N Q : ℝ} {q : ℕ}

lemma mod_card (h : A.middle Q) : Under A.r (rank+101) (modset a Q).card :=
  ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr (card_filter_le _ _)).trans (A.mid_card h).hi⟩

lemma mod_sum (h : A.middle Q) {f : ℕ → ℝ}
    (hf : ∀ q ∈ modset a Q, f q ≤ A.r^(rank-10000)) :
    ∑ q ∈ modset a Q, f q ≤ A.limit := by
  refine (sum_le_card_nsmul _ _ _ hf).trans ?_
  rw [nsmul_eq_mul]
  exact (((A.mod_card h).mul (A.pow (rank-10000))).mono A.one
    (by decide : _ ≤ 2*rank-2000)).hi

lemma ratio {x : ℝ} (hx : Under A.r (rank+101) x) (h : A.middle Q)
    (hq : q ∈ dyadicIoc Q) : Under A.r 201 (x/q) := by
  have hp := A.mid_nat h hq
  refine ⟨div_nonneg hx.lo (Nat.cast_nonneg _), (div_le_iff₀ (by positivity)).mpr ?_⟩
  refine hx.hi.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (A.in_mid h hq).1 (A.pow _).lo))
  rw [← pow_add]
  exact A.mono (by decide)

lemma ratioPhi {x : ℝ} (hx : Under A.r (rank+101) x) (h : A.middle Q)
    (hq : q ∈ dyadicIoc Q) : Under A.r 202 (x/q.totient) := by
  have hp := A.mid_nat h hq
  have ht := Nat.totient_pos.mpr hp
  refine ⟨div_nonneg hx.lo (Nat.cast_nonneg _), (div_le_iff₀ (by positivity)).mpr ?_⟩
  have hr := (div_le_iff₀ (by positivity : (0:ℝ) < q)).mp (A.ratio hx h hq).hi
  refine hr.trans (le_trans (mul_le_mul_of_nonneg_left
    (A.phi _ hp (A.in_mid h hq).2.hi (by decide)) (A.pow _).lo) ?_)
  rw [mul_comm (q.totient:ℝ),← mul_assoc,← pow_succ]

lemma root (h : A.middle Q) (hq : q ∈ dyadicIoc Q) :
    Under A.r (rank/2+51) (Real.sqrt q) := by
  have hr := A.pos
  refine ⟨Real.sqrt_nonneg _,(Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)⟩
  rw [← pow_mul]
  exact (A.in_mid h hq).2.hi.trans (A.mono (by decide))

lemma charge (hm : A.middle M) (h : A.middle Q) (hq : q ∈ dyadicIoc Q) :
    Under A.r (rank/2+300) (2*Smooth.chargeTotal q (topI M)) := by
  have hd := A.up (Nat.cast_nonneg _) (A.dyadic_divisor h hq)
  have hl := A.small_log (A.in_mid h hq).2.hi (by decide)
  have hr := A.ratio (A.upper hm) h hq
  have h₁ := hr.mul hd
  have h₂ := (hd.mul (A.root h hq)).mul
    (hr.add (A.twice.mul (hl.add A.twice A.two)) A.two)
  have h₃ := A.twice.mul (hd.mul (A.zero.add hl A.two))
  exact (A.twice.mul (h₃.mul (h₁.add h₂ A.two))).mono A.one (by decide)

lemma smooth_mod {F G : Family} (hf : A.Good F) (hg : A.Good G)
    (hm : A.middle M) (hq : A.middle Q) (hq' : q ∈ modset a Q) (N : ℝ) :
    ‖form (dyadicIoc M) (dyadicIoc N) (F.smooth (cutoff A.z)) (G.smooth (cutoff A.z))
      (apWeightC a q)‖ ≤ A.r^(rank-10000) := by
  obtain ⟨hu,ha⟩ := mem_filter.mp hq'
  letI : NeZero q := ⟨(A.mid_nat hq hu).ne'⟩
  rw [as_Icc,as_Icc]
  have ht := A.charge hm hq hu
  have h₁ := hg.normMass.mul (A.cut.mul ((A.pow 4).mul ht))
  have h₂ := hf.normMass.mul (A.cut.mul ((A.pow 4).mul h₁))
  exact (Smooth.pair_le ha F G (botI_pos M) (botI_pos N) A.short).trans
    (h₂.mono A.one (by decide : _ ≤ rank-10000)).hi

lemma smooth_total {F G : Family} (hf : A.Good F) (hg : A.Good G) (hm : A.middle M)
    (hq : A.middle Q) (N : ℝ) :
    total a Q (dyadicIoc M) (dyadicIoc N) (F.smooth (cutoff A.z)) (G.smooth (cutoff A.z)) ≤
    A.limit :=
  A.mod_sum hq (fun q hh => A.smooth_mod hf hg hm hq hh N)

lemma rem_unit {F : Family} (hf : A.Good F) (hm : A.middle M)
    (hq : A.middle Q) (hh : q ∈ dyadicIoc Q) :
    Under A.r (rank-20000) ‖unitSum (dyadicIoc M) q (F.rem (cutoff A.z))‖ := by
  obtain ⟨p,hp⟩ := field_prime (A.mid1 hm)
  refine ⟨norm_nonneg _,?_⟩
  rw [as_Icc]
  refine ((A.data hm hp hf).unit_le (A.mid_nat hq hh)).trans ?_
  have hz := A.zreal
  rw [div_mul_eq_mul_div,one_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hl := A.up (Nat.cast_nonneg _) (A.dyadic_divisor hq hh)
  have h0 : A.r^30000000 ≤ (A.z:ℝ)^300000000 :=
    A.zlo.trans (le_self_pow₀ A.z1 (by decide))
  refine (hl.mul (A.field_size hm hp)).hi.trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left h0 (A.pow _).lo))
  rw [← pow_add]
  exact A.mono (by decide)

lemma rem_mean {F : Family} {g : ℕ → ℂ} (hf : A.Good F)
    (hm : A.middle M) (hn : A.middle N) (hq : A.middle Q) (hh : q ∈ dyadicIoc Q)
    (hg : ∀ n ∈ dyadicIoc N, ‖g n‖ ≤ A.loss) :
    ‖unitSum (dyadicIoc M) q (F.rem (cutoff A.z)) * unitSum (dyadicIoc N) q g / q.totient‖ ≤
    A.r^(rank-10000) := by
  have ht : ‖unitSum (dyadicIoc N) q g‖ ≤ (dyadicIoc N).card * A.loss := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ A.loss (fun n h =>
      hg n (mem_filter.mp h).1)).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) A.lp.le
  rw [norm_div,norm_mul,Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
    (Nat.cast_nonneg _)).trans ?_
  rw [mul_div_assoc,mul_comm (↑(dyadicIoc N).card:ℝ) A.loss,mul_div_assoc]
  have h := (A.rem_unit hf hm hq hh).mul ((A.pow 10).mul (A.ratioPhi (A.mid_card hn) hq hh))
  exact
    (h.mono A.one (by decide : _ ≤ rank-10000)).hi

end Frame
end Conjectures.Goldbach.Maynard11over21.Single
end

/- CoreEmbed -/
/- Comparing the integer dyads and their extensions by zero with
the natural indexing and the cyclic interval used in the sieve. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Complements.Amplification
open scoped BigOperators Classical

def extendBy (M B : ℝ) (f : ℕ → ℂ) (x : ℤ) :=
  if x ∈ dyad M then f x.toNat / (B:ℂ) else 0

lemma dyad_cast {M : ℝ} (h : 0 ≤ M) {m : ℕ} :
    (m:ℤ) ∈ dyad M ↔ m ∈ dyadicIoc M := by
  rw [mem_dyad,in_dyad h,Int.cast_natCast]

lemma dyad_int {M : ℝ} (h : 0 ≤ M) {x : ℤ} (hx : x ∈ dyad M) :
    (x.toNat:ℤ) = x := by
  have : (0:ℝ) < x := h.trans_lt (mem_dyad.mp hx).1
  exact Int.toNat_of_nonneg (by exact_mod_cast this.le)

lemma dyad_sum {R : Type*} [AddCommMonoid R] {M : ℝ} (h : 0 ≤ M) (g : ℤ → R) :
    ∑ x ∈ dyad M, g x = ∑ n ∈ dyadicIoc M, g n := by
  symm
  refine sum_nbij' (fun n => (n:ℤ)) Int.toNat (fun _ hn => (dyad_cast h).mpr hn)
    (fun x hx => (dyad_cast h).mp (by rwa [dyad_int h hx])) (fun _ _ => by simp)
    (fun x hx => dyad_int h hx) (fun _ _ => rfl)

lemma extended {M : ℝ} (h : 0 ≤ M) (B : ℝ) (f : ℕ → ℂ) {n : ℕ} (hn : n ∈ dyadicIoc M) :
    extendBy M B f n = f n / (B:ℂ) := by
  rw [extendBy,ite_eq_left ((dyad_cast h).mpr hn),Int.toNat_natCast]

lemma extend_bound {M B : ℝ} (h : 0 ≤ M) (hb : 0 < B) {f : ℕ → ℂ}
    (hf : ∀ n ∈ dyadicIoc M, ‖f n‖ ≤ B) (x : ℤ) : ‖extendBy M B f x‖ ≤ 1 := by
  unfold extendBy
  split
  · rename_i hx
    rw [norm_div,Complex.norm_of_nonneg hb.le,div_le_one hb]
    exact hf _ ((dyad_cast h).mp (by rwa [dyad_int h hx]))
  simp

lemma lift_centered {M : ℝ} {p : ℕ} [NeZero p] (h : 0 ≤ M) (hp : FieldSize M p)
    (B : ℝ) (f : ℕ → ℂ) {x : ℤ} (hx : 2*|x| < (p:ℤ)) :
    liftSlice p (botI M) (topI M) B f (x:ZMod p) = extendBy M B f x := by
  have hp' := hp.left
  have hu : topI M < p := by have := NeZero.pos p;omega
  by_cases hm : x ∈ dyad M
  · have he := dyad_int h hm
    have hn := (dyad_cast h).mp (show (x.toNat:ℤ) ∈ dyad M from by rwa [he])
    rw [extendBy,ite_eq_left hm]
    have hc : (x:ZMod p) = (x.toNat:ZMod p) := by
      simpa only [Int.cast_natCast] using congrArg (fun y : ℤ => (y:ZMod p)) he.symm
    rw [hc,liftSlice_apply hu (as_Icc M ▸ hn)]
  have hn : (x:ZMod p).val ∉ Icc (botI M) (topI M) := by
    intro hn
    have hl := (mem_Icc.mp hn).2
    have hd : (p:ℤ) ∣ x - ↑(x:ZMod p).val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp
    have hneg := neg_abs_le x
    have hpos := le_abs_self x
    have he := sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))
    exact hm (he.symm ▸ (dyad_cast h).mpr (show (x:ZMod p).val ∈ dyadicIoc M from by
      rwa [as_Icc]))
  simp only [liftSlice,clip,ite_eq_right hn,zero_div,extendBy,ite_eq_right hm]

lemma raw_response {a : ℤ} {M N : ℝ} (hm : 0 ≤ M) (hn : 0 ≤ N)
    (f g : ℕ → ℂ) (B : ℝ) (q : ℕ) :
    response M N a (extendBy M B f) (extendBy N B g) q =
      form (dyadicIoc M) (dyadicIoc N) f g (hit a q) / (B:ℂ)^2 := by
  rw [response,dyad_sum hn,form,sum_comm (s:=dyadicIoc M),sum_div]
  refine sum_congr rfl fun n h₁ => ?_
  rw [sum_filter,dyad_sum hm,sum_div]
  refine sum_congr rfl fun m h₂ => ?_
  rw [extended hm B f h₂,extended hn B g h₁,hit,Nat.cast_mul]
  split <;> ring

lemma raw_nat {a : ℤ} {M N Q B : ℝ} (hm : 0 ≤ M) (hn : 0 ≤ N) (hq : 0 ≤ Q)
    (f g : ℕ → ℂ) (hb : 0 < B) :
    (∑ q ∈ modset a Q, ‖form (dyadicIoc M) (dyadicIoc N) f g (hit a q)‖) =
      raw M N Q a (extendBy M B f) (extendBy N B g) * B^2 := by
  rw [raw,sum_filter,dyad_sum hq,sum_mul,modset,sum_filter]
  refine sum_congr rfl fun q h => ?_
  rw [raw_response hm hn,norm_div,norm_pow,Complex.norm_of_nonneg hb.le]
  have he : IsCoprime (q:ℤ) a ↔ q.Coprime a.natAbs := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
  simp only [he,ite_mul,zero_mul,div_mul_cancel₀ _ (pow_ne_zero _ hb.ne')]

end Conjectures.Goldbach.Maynard11over21.Single
end

/- CoreSignal -/
/- The exact remaining input and its application on a prime product.
All normalization and all coprime sums are accounted for here. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Complements.Amplification Sampling.Cubes
open scoped BigOperators Classical

namespace Frame
variable {a : ℤ} (A : Frame a) {M N Q : ℝ}

def Signal : Prop :=
  ∀ {M N Q : ℝ}, A.middle M → A.middle N → A.middle Q →
    ∀ {p : ℕ} [NeZero p] [Fact p.Prime], FieldSize M p →
    ∀ (F ξ : ℤ → ℂ) (f : ZMod p → ℂ),
      (∀ m, ‖F m‖ ≤ 1) → (∀ n, ‖ξ n‖ ≤ 1) → (∀ u, ‖f u‖ ≤ 1) →
      (∀ m, m ∉ dyad M → F m = 0) → (∀ n, n ∉ dyad N → ξ n = 0) →
      (∀ m : ℤ, 2*|m| < (p:ℤ) → f m = F m) →
      gowersNorm 3 f ≤ A.Y^(-cubicRate) →
      raw M N Q a F ξ ≤ A.r^(2*rank-3000)

lemma rem_hit (hs : A.Signal) {F : Family} {g : ℕ → ℂ}
    (hf : A.Good F) (hm : A.middle M) (hn : A.middle N) (hq : A.middle Q)
    (hg : ∀ n ∈ dyadicIoc N, ‖g n‖ ≤ A.loss) :
    ∑ q ∈ modset a Q, ‖form (dyadicIoc M) (dyadicIoc N) (F.rem (cutoff A.z)) g (hit a q)‖ ≤
      A.limit := by
  obtain ⟨p,hp⟩ := field_prime (A.mid1 hm)
  letI : Fact p.Prime := ⟨hp.prime⟩
  letI : NeZero p := ⟨hp.prime.ne_zero⟩
  have h1 := (A.mid_pos hm).le
  have h2 := (A.mid_pos hn).le
  rw [raw_nat h1 h2 (A.mid_pos hq).le _ _ A.lp]
  have hrem : ∀ m ∈ dyadicIoc M, ‖F.rem (cutoff A.z) m‖ ≤ A.loss := by
    rw [as_Icc]
    exact A.rem_loss hm hf
  have hu := hs hm hn hq hp _ _ (A.lift F M p)
    (extend_bound h1 A.lp hrem) (extend_bound h2 A.lp hg) (A.lift_bound hm hf)
    (fun m h => ite_eq_right h) (fun n h => ite_eq_right h)
    (fun _ h => lift_centered h1 hp _ _ h) (A.lift_small hm hp hf)
  refine (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans ?_
  rw [loss,← pow_mul,← pow_add]
  exact A.mono (by decide)

lemma rem_total (hs : A.Signal) {F : Family} {g : ℕ → ℂ}
    (hf : A.Good F) (hm : A.middle M) (hn : A.middle N) (hq : A.middle Q)
    (hg : ∀ n ∈ dyadicIoc N, ‖g n‖ ≤ A.loss) :
    total a Q (dyadicIoc M) (dyadicIoc N) (F.rem (cutoff A.z)) g ≤ 2*A.limit := by
  rw [total,two_mul]
  refine le_trans ?_ (add_le_add (A.rem_hit hs hf hm hn hq hg)
    (A.mod_sum hq (fun q h => A.rem_mean hf hm hn hq (mem_filter.mp h).1 hg)))
  rw [← sum_add_distrib]
  exact sum_le_sum fun q h => by rw [form.disc];exact norm_sub_le _ _

lemma weighted (hs : A.Signal) {F G : Family} (hf : A.Good F) (hg : A.Good G)
    (hm : A.middle M) (hn : A.middle N) (hq : A.middle Q) :
    total a Q (dyadicIoc M) (dyadicIoc N) F.primes G.primes ≤ 5*A.limit := by
  have h₁ := A.rem_total hs hf hm hn hq (g:=G.primes)
    (fun n h => (hg.primes_le (A.in_mid hn h).2.hi).trans (A.mono (by decide : 4 ≤ 10)))
  have h₂ := A.rem_total hs hg hn hm hq (g:=F.smooth (cutoff A.z))
    (fun n h => (hf.smooth_le (A.in_mid hm h).2.hi).trans (A.mono (by decide : 9 ≤ 10)))
  have h₃ := A.smooth_total hf hg hm hq N
  refine le_trans ?_ ((add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring))
  unfold total
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  rw [F.breakup G _ _ _ (cutoff A.z)]
  exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)

end Frame
end Conjectures.Goldbach.Maynard11over21.Single
end

/- CorePrime -/
/- Splitting the distinguished von Mangoldt coordinate. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset ArithmeticFunction
open scoped BigOperators Classical

def logPrime (n : ℕ) : ℂ := if n.Prime then mang n else 0
def onlyPrime (n : ℕ) : ℂ := if n.Prime then 1 else 0
def restPrime (n : ℕ) : ℂ := if ¬n.Prime then mang n else 0

lemma restPrime_mass {L H : ℕ} (hl : 0 < L) (hh : 0 < H) :
    ∑ n ∈ Icc L H, ‖restPrime n‖ ≤ 2 * Real.sqrt H * Real.log H := by
  have h := Chebyshev.psi_sub_theta_le (by exact_mod_cast hh : (1:ℝ) ≤ H)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast] at h
  simp only [restPrime,apply_ite (fun c : ℂ => ‖c‖),norm_zero,mang,Complex.norm_of_nonneg vonMangoldt_nonneg,← sum_filter]
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _
    (show Icc L H ⊆ Ioc 0 H from fun n hn => mem_Ioc.mpr
      ⟨hl.trans_le (mem_Icc.mp hn).1,(mem_Icc.mp hn).2⟩)) (fun _ _ _ => vonMangoldt_nonneg)).trans h

namespace Family
variable (F : Family)

def piece (w : ℕ → ℂ) (n : ℕ) :=
  ∑ b ∈ F.s, F.β b * (if b ∣ n then clip F.low F.high w (n/b) else 0)

def logs := F.piece logPrime
def plain := F.piece onlyPrime
def extra := F.piece restPrime

lemma piece_add (w v : ℕ → ℂ) : F.piece (w+v) = F.piece w + F.piece v := by
  funext n
  simp only [piece,clip,Pi.add_apply]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun b _ => by split_ifs <;> ring

lemma piece_mang : F.piece mang = F.primes := by
  funext n
  rw [primes_eq,piece]
  exact sum_congr rfl fun b hb => by rw [F.clipped_multiples (F.pos b hb)]

lemma prime_split : F.primes = F.logs + F.extra := by
  have h : mang = logPrime + restPrime := by
    funext n
    by_cases hn : n.Prime <;> simp [logPrime,restPrime,hn]
  rw [← piece_mang,h,piece_add]
  rfl

lemma piece_conv (w : ℕ → ℂ) {n : ℕ} (hn : 0 < n) :
    F.piece w n = ∑ b ∈ n.divisors, F.active b * clip F.low F.high w (n/b) := by
  have he : n.divisors.filter (· ∈ F.s) = F.s.filter (· ∣ n) := by
    ext b
    simp [Nat.mem_divisors,hn.ne',and_comm]
  simp only [piece,active,ite_mul,zero_mul,mul_ite,mul_zero,← sum_filter,he]

lemma divide_fiber (s : Finset ℕ) {b : ℕ} (hb : 0 < b) (w g : ℕ → ℂ) :
    (∑ n ∈ s, (if b ∣ n then clip F.low F.high w (n/b) else 0) * g n) =
      ∑ k ∈ Icc F.low F.high with b*k ∈ s, w k * g (b*k) := by
  simp only [clip,ite_mul,zero_mul,← sum_filter]
  symm
  refine sum_nbij' (b*·) (·/b) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
    simp only [mem_filter,Nat.mul_div_cancel_left _ hb,dvd_mul_right,h₁,h₂,and_self]
  · intro n hn
    obtain ⟨hm,hk⟩ := mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨hk,by rwa [Nat.mul_div_cancel' h₂]⟩
  · exact fun _ _ => Nat.mul_div_cancel_left _ hb
  · exact fun _ hn => Nat.mul_div_cancel' (mem_filter.mp (mem_filter.mp hn).1).2
  · intro k hk
    rw [Nat.mul_div_cancel_left _ hb]

lemma piece_sum (s : Finset ℕ) (w g : ℕ → ℂ) :
    (∑ n ∈ s, F.piece w n * g n) =
      ∑ b ∈ F.s, F.β b * ∑ k ∈ Icc F.low F.high with b*k ∈ s, w k * g (b*k) := by
  simp only [piece,sum_mul,mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun b hb => by rw [← mul_sum,F.divide_fiber s (F.pos b hb)]

lemma piece_abs (s : Finset ℕ) (w : ℕ → ℂ) :
    (∑ n ∈ s, ‖F.piece w n‖) ≤ F.mass * ∑ k ∈ Icc F.low F.high, ‖w k‖ := by
  refine (sum_le_sum (fun n _ => norm_sum_le _ (fun b => F.β b *
    (if b ∣ n then clip F.low F.high w (n/b) else 0)))).trans ?_
  rw [sum_comm,mass,sum_mul]
  refine sum_le_sum fun b hb => ?_
  simp only [norm_mul,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hp := F.pos b hb
  simp only [clip,apply_ite (fun c : ℂ => ‖c‖),norm_zero,← sum_filter]
  refine inject_sum_le (·/b) (fun n hn => (mem_filter.mp hn).2) ?_
    (fun _ _ => norm_nonneg _) (fun _ _ => le_rfl)
  intro n hn m hm he
  have h1 := (mem_filter.mp (mem_filter.mp hn).1).2
  have h2 := (mem_filter.mp (mem_filter.mp hm).1).2
  exact (Nat.mul_div_cancel' h1).symm.trans ((congrArg (b*·) he).trans (Nat.mul_div_cancel' h2))

lemma extra_bound (s : Finset ℕ) (hh : 0 < F.high) :
    ∑ n ∈ s, ‖F.extra n‖ ≤ F.mass * (2 * Real.sqrt F.high * Real.log F.high) :=
  (F.piece_abs s _).trans (mul_le_mul_of_nonneg_left
    (restPrime_mass F.positive hh) F.mass_nonneg)

end Family
end Conjectures.Goldbach.Maynard11over21.Single
end

/- CoreExtra -/
/- The power coordinates other than primes have small total mass. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset ArithmeticFunction
open scoped BigOperators Classical

namespace Frame
variable {a : ℤ} {A : Frame a} {F : Family} {M : ℝ}

namespace Good
variable (g : A.Good F)
include g

lemma level_start : A.r^200000 ≤ F.high :=
  (A.mono (by decide : 200000 ≤ 30000000)).trans (A.zlo.trans
    (Nat.cast_le.mpr ((le_self_pow₀ A.zp (by decide : (1000000000000:ℕ) ≠ 0)).trans
      (g.low.trans g.order))))

lemma square_mass : Under A.r (rank-99000) (F.mass * Real.sqrt F.high) := by
  have hr := A.pos
  have hs : A.r^100000 ≤ Real.sqrt F.high := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [← pow_mul]
    exact g.level_start
  refine ⟨mul_nonneg F.mass_nonneg (Real.sqrt_nonneg _),?_⟩
  apply le_of_mul_le_mul_right _ (by positivity : 0 < A.r^100000)
  calc
    _ ≤ F.mass * Real.sqrt F.high * Real.sqrt F.high :=
      mul_le_mul_of_nonneg_left hs (mul_nonneg F.mass_nonneg (Real.sqrt_nonneg _))
    _ ≤ _ := by
      rw [mul_assoc,Real.mul_self_sqrt (by positivity),← pow_add]
      exact g.mass.trans (A.mono (by decide))

lemma extra (s : Finset ℕ) : Under A.r (rank-90000) (∑ n ∈ s, ‖F.extra n‖) := by
  refine ⟨sum_nonneg fun _ _ => norm_nonneg _,(F.extra_bound _ g.hp).trans ?_⟩
  have ht := (g.square_mass.mul A.twice).mul (A.small_log g.high (by decide))
  exact le_trans (le_of_eq (by ring : F.mass * (2*Real.sqrt F.high*Real.log F.high) =
    F.mass * Real.sqrt F.high * 2 * Real.log F.high))
    (ht.mono A.one (by decide : _ ≤ rank-90000)).hi

lemma log_cap' {n : ℕ} (hn : 0 < n) :
    ‖clip F.low F.high logPrime n‖ ≤ Real.log F.high := by
  have he : 0 ≤ Real.log F.high := Real.log_nonneg (by exact_mod_cast g.hp)
  rw [clip,logPrime]
  split
  · rename_i hm
    split
    · rw [mang,Complex.norm_of_nonneg vonMangoldt_nonneg]
      exact vonMangoldt_le_log.trans (log_cap g.hp (mem_Icc.mp hm).2)
    · simpa using he
  · simpa using he

lemma logs (h : A.middle M) {n : ℕ} (hn : n ∈ dyadicIoc M) :
    ‖F.logs n‖ ≤ A.loss := by
  have hp := A.mid_nat h hn
  have hn' := A.up (Nat.cast_nonneg _) (A.dyadic_divisor h hn)
  have ht := hn'.mul (A.first.mul (A.small_log g.high (by decide)))
  rw [Family.logs,F.piece_conv _ hp]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (ht.mono A.one (by decide : _ ≤ 10)).hi
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun d hd => ?_
  have hv := Nat.div_pos (Nat.le_of_dvd hp (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)
  rw [norm_mul]
  exact mul_le_mul (F.active_le A.pos g.weight d) (g.log_cap' hv) (norm_nonneg _) A.pos.le

end Good

end Frame
end Conjectures.Goldbach.Maynard11over21.Single
end

/- CoreAbsolute -/
/- The average of the absolute progression kernel at a fixed product.
The product is too large to equal a, so its shift has few divisors. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset
open scoped BigOperators Classical

lemma abs_ap (a : ℤ) (q n : ℕ) : ‖apWeightC a q n‖ ≤
    (if (q:ℤ) ∣ (n:ℤ)-a then 1 else 0) + 1/(q.totient:ℝ) := by
  rw [ap_eq,hit]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · split <;> simp
  · split
    · rw [norm_div,norm_one,Complex.norm_natCast]
    · rw [norm_zero]; positivity

lemma hit_sum {a : ℤ} {n : ℕ} (hn : (n:ℤ) ≠ a) (s : Finset ℕ) :
    (∑ q ∈ s, if (q:ℤ) ∣ (n:ℤ)-a then (1:ℝ) else 0) ≤
      (((n:ℤ)-a).natAbs.divisors.card:ℝ) := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  refine Nat.cast_le.mpr (card_le_card fun q h => ?_)
  exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp (mem_filter.mp h).2,
    Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hn)⟩

namespace Frame
variable {a : ℤ} (A : Frame a) {M N Q : ℝ}

lemma cost_phi (h : A.middle Q) :
    ∑ q ∈ modset a Q, 1/(q.totient:ℝ) ≤ A.r^202 := by
  have hr := A.pos
  have hh (q : ℕ) (hq : q ∈ modset a Q) :
      1/(q.totient:ℝ) ≤ A.r / A.r^(rank-100) := by
    have hm := (mem_filter.mp hq).1
    have hp := A.mid_nat h hm
    have ht := Nat.totient_pos.mpr hp
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact (A.in_mid h hm).1.trans (A.phi _ hp (A.in_mid h hm).2.hi (by decide))
  refine (sum_le_card_nsmul _ _ _ hh).trans ?_
  rw [nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity),← pow_add]
  exact ((A.mod_card h).mul A.first).hi.trans (A.mono (by decide))

lemma abs_sum (h : A.middle Q) (hm : A.middle M) (hn : A.middle N)
    {m n : ℕ} (hu : m ∈ dyadicIoc M) (hv : n ∈ dyadicIoc N) :
    ∑ q ∈ modset a Q, ‖apWeightC a q (m*n)‖ ≤ A.r^203 := by
  have hm' := A.in_mid hm hu
  have hn' := A.in_mid hn hv
  have hl : A.r ≤ M := (le_self_pow₀ A.one (by decide : rank-100 ≠ 0)).trans hm.1
  have he : (↑(m*n:ℕ):ℤ) ≠ a := by
    have h1 := (A.size.trans hl).trans_lt ((in_dyad (A.mid_pos hm).le).mp hu).1
    have h2 := Nat.cast_le (α:=ℝ) |>.mpr (Nat.le_mul_of_pos_right m (A.mid_nat hn hv))
    exact_mod_cast ((le_abs_self _).trans_lt (h1.trans_le h2)).ne'
  have hg : Under A.r 1 |(a:ℝ)| := A.up (abs_nonneg _) A.size
  have ha := (hm'.2.mul hn'.2).add hg A.two
  have hd : (↑((↑(m*n:ℕ):ℤ)-a).natAbs:ℝ) ≤ A.r^(2*rank+203) := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Int.cast_sub,
      Int.cast_natCast,Nat.cast_mul]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)*n)];exact ha.hi)
  refine (sum_le_sum fun q _ => abs_ap a q (m*n)).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add ((hit_sum he _).trans (A.divs hd (by decide))) (A.cost_phi h)).trans ?_
  exact (A.first.add (A.pow 202) A.two).hi

lemma extra_total {F : Family} {g : ℕ → ℂ} (hf : A.Good F)
    (hm : A.middle M) (hn : A.middle N) (h : A.middle Q)
    (hg : ∀ n ∈ dyadicIoc N, ‖g n‖ ≤ A.loss) :
    total a Q (dyadicIoc M) (dyadicIoc N) F.extra g ≤ A.limit := by
  refine le_trans (b:=∑ q ∈ modset a Q, ∑ m ∈ dyadicIoc M,
    ∑ n ∈ dyadicIoc N, ‖F.extra m * g n‖ * ‖apWeightC a q (m*n)‖) ?_ ?_
  · refine sum_le_sum fun q _ => (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
    exact (norm_sum_le _ _).trans (sum_le_sum fun n _ => (norm_mul _ _).le)
  rw [sum_comm]
  have hd := A.mid_card hn
  have ht := (hf.extra (dyadicIoc M)).mul (hd.mul ((A.pow 10).mul (A.pow 203)))
  refine le_trans ?_ (ht.mono A.one (by decide : _ ≤ 2*rank-2000)).hi
  rw [sum_mul]
  refine sum_le_sum fun m hu => ?_
  rw [sum_comm,← nsmul_eq_mul,← sum_const,mul_sum]
  refine sum_le_sum fun n hv => ?_
  rw [← mul_sum,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hg n hv) (A.abs_sum h hm hn hu hv)
    (sum_nonneg fun _ _ => norm_nonneg _) A.lp.le) (norm_nonneg _)

end Frame
end Conjectures.Goldbach.Maynard11over21.Single
end

/- CoreLogs -/
/- Removing both prime power errors, then removing the two logarithms
using uniformity in the distinguished upper endpoints. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset ArithmeticFunction
open scoped BigOperators Classical

lemma total_comm (a : ℤ) (Q : ℝ) (s t : Finset ℕ) (f g : ℕ → ℂ) :
    total a Q s t f g = total a Q t s g f := by
  simp only [total,form.comm s t f g]

lemma Family.remove (F G : Family) (s t : Finset ℕ) (K : ℕ → ℂ) :
    form s t F.logs G.logs K = form s t F.primes G.primes K -
      form s t F.extra G.primes K - form t s G.extra F.logs K := by
  rw [F.prime_split,form.add_left,add_sub_cancel_right,G.prime_split,form.add_right,
    form.comm t s,add_sub_cancel_right]

lemma Frame.log_total {a : ℤ} (A : Frame a) (hs : A.Signal) {F G : Family}
    (hf : A.Good F) (hg : A.Good G) {M N Q : ℝ}
    (hm : A.middle M) (hn : A.middle N) (hq : A.middle Q) :
    total a Q (dyadicIoc M) (dyadicIoc N) F.logs G.logs ≤ 7*A.limit := by
  have h₁ := A.weighted hs hf hg hm hn hq
  have h₂ := A.extra_total hf hm hn hq (g:=G.primes)
    (fun n h => (hg.primes_le (A.in_mid hn h).2.hi).trans (A.mono (by decide : 4 ≤ 10)))
  have h₃ := A.extra_total hg hn hm hq (g:=F.logs) (fun _ h => hf.logs hm h)
  refine le_trans ?_ ((add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring))
  unfold total
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  rw [F.remove G]
  exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)

namespace Family
variable (F : Family)

def shorter (u : ℕ) : Family := {F with high := u}

def column (s t : Finset ℕ) (g K : ℕ → ℂ) (k : ℕ) :=
  ∑ b ∈ F.s, F.β b * if b*k ∈ s then (∑ n ∈ t, g n * K (b*k*n)) else 0

lemma expand (s t : Finset ℕ) (g K w : ℕ → ℂ) :
    form s t (F.piece w) g K =
      ∑ k ∈ Icc F.low F.high, w k * F.column s t g K k := by
  rw [form.left,piece_sum]
  simp only [sum_filter,column,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun b _ => by split <;> ring

lemma logs_prefix (s t : Finset ℕ) (g K : ℕ → ℂ) (u : ℕ) :
    form s t (F.shorter u).logs g K =
      ∑ k ∈ Icc F.low u, logPrime k * F.column s t g K k := by
  exact (F.shorter u).expand s t g K logPrime

lemma unlog (s t : Finset ℕ) (g K : ℕ → ℂ) :
    form s t F.plain g K =
      ∑ k ∈ Icc F.low F.high, ((Real.log k)⁻¹:ℝ) *
        (logPrime k * F.column s t g K k) := by
  rw [plain,expand]
  refine sum_congr rfl fun k _ => ?_
  rw [onlyPrime,logPrime]
  by_cases hk : k.Prime
  · have hp : 0 < Real.log k := Real.log_pos (by exact_mod_cast hk.one_lt)
    rw [ite_eq_left hk,ite_eq_left hk,mang,vonMangoldt_apply_prime hk,
      Complex.ofReal_inv,← mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne')]
  simp [hk]

lemma drop_log {B : ℝ} {a : ℤ} {Q : ℝ} {s t : Finset ℕ} {g : ℕ → ℂ}
    (hl : 2 ≤ F.low) (hb : 0 ≤ B)
    (h : ∀ u ∈ Icc F.low F.high, total a Q s t (F.shorter u).logs g ≤ B) :
    total a Q s t F.plain g ≤ 2*B := by
  have hpos (n : ℕ) (hn : F.low ≤ n) : 0 < Real.log n :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  let f (q n : ℕ) := logPrime n * F.column s t g (apWeightC a q) n
  have hf (u : ℕ) (hu : u ∈ Icc F.low F.high) :
      ∑ q ∈ modset a Q, ‖∑ n ∈ Icc F.low u, f q n‖ ≤ B := by
    simpa only [total,logs_prefix,f] using h u hu
  simp only [total,unlog]
  refine (abel_sum_decreasing_norm_le (modset a Q) (c:=fun n => (Real.log n)⁻¹)
    (g:=f) hb (fun n hn => (inv_pos.mpr (hpos _ (mem_Icc.mp hn).1)).le) ?_ hf).trans ?_
  · intro n hn
    have h' := (mem_Icc.mp hn).1
    have hn' : 0 < n := by omega
    simpa only [one_div] using one_div_le_one_div_of_le (hpos n h')
      (Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_succ n)))
  · apply mul_le_mul_of_nonneg_right _ hb
    split
    · have hl' : (2:ℝ) ≤ F.low := by exact_mod_cast hl
      have h1 := Real.log_le_log (by norm_num : (0:ℝ) < 2) hl'
      rw [inv_le_iff_one_le_mul₀ (hpos _ le_rfl)]
      linarith [Real.log_two_gt_d9]
    · norm_num

end Family

end Conjectures.Goldbach.Maynard11over21.Single
end

/- CorePlain -/
/- A prime tuple of length at most three occupies three dyads. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset
open scoped BigOperators Classical

def broad (M : ℝ) : Finset ℕ := Ioc ⌊M⌋₊ ⌊8*M⌋₊

lemma broad_mem {M : ℝ} (h : 0 ≤ M) {m : ℕ} :
    m ∈ broad M ↔ M < m ∧ (m:ℝ) ≤ 8*M := by
  rw [broad,mem_Ioc,Nat.floor_lt h,Nat.le_floor_iff (by positivity)]

lemma join_Ioc {a b c : ℕ} (h : a ≤ b) (k : b ≤ c) (f : ℕ → ℂ) :
    (∑ n ∈ Ioc a b, f n) + ∑ n ∈ Ioc b c, f n = ∑ n ∈ Ioc a c, f n := by
  have hd : Disjoint (Ioc a b) (Ioc b c) := disjoint_left.mpr fun _ h₁ h₂ =>
    (mem_Ioc.mp h₂).1.not_ge (mem_Ioc.mp h₁).2
  have he : Ioc a b ∪ Ioc b c = Ioc a c := by
    ext n
    simp only [mem_union,mem_Ioc]
    omega
  rw [← sum_union hd,he]

lemma broad_sum {M : ℝ} (h : 0 ≤ M) (f : ℕ → ℂ) :
    ∑ n ∈ broad M, f n =
    (∑ n ∈ dyadicIoc M, f n) + (∑ n ∈ dyadicIoc (2*M), f n) +
      ∑ n ∈ dyadicIoc (4*M), f n := by
  have h1 := Nat.floor_mono (show M ≤ 2*M by linarith)
  have h2 := Nat.floor_mono (show 2*M ≤ 4*M by linarith)
  have h3 := Nat.floor_mono (show 4*M ≤ 8*M by linarith)
  rw [broad,dyadicIoc,dyadicIoc,dyadicIoc,show 2*(2*M)=4*M by ring,show 2*(4*M)=8*M by ring,
    join_Ioc h1 h2,join_Ioc (h1.trans h2) h3]

lemma broad_total {a : ℤ} {s : Finset ℕ} {M Q B : ℝ} {f g : ℕ → ℂ}
    (hm : 0 ≤ M)
    (h : ∀ t : ℝ, 1 ≤ t → t ≤ 64 → total a Q (dyadicIoc (t*M)) s f g ≤ B) :
    total a Q (broad M) s f g ≤ 3*B := by
  have h₁ := h 1 (by norm_num) (by norm_num)
  rw [one_mul] at h₁
  refine le_trans ?_ ((add_le_add (add_le_add h₁ (h 2 (by norm_num) (by norm_num)))
    (h 4 (by norm_num) (by norm_num))).trans_eq (by ring))
  unfold total form
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  rw [broad_sum hm]
  exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)

namespace Frame
variable {a : ℤ} {A : Frame a} {F G : Family} {M N Q : ℝ}

lemma Good.shorten (hf : A.Good F) {u : ℕ} (hu : u ∈ Icc F.low F.high) :
    A.Good (F.shorter u) := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hu
  exact ⟨hf.low,h₁,(Nat.cast_le.mpr h₂).trans hf.high,
    fun b hb => (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₂) (Nat.cast_nonneg b)).trans
      (hf.support b hb),hf.weight,hf.rough,hf.split⟩

lemma plain_total (hs : A.Signal) (hf : A.Good F) (hg : A.Good G)
    (hm : A.middle M) (hn : A.middle N) (hq : A.middle Q) :
    total a Q (dyadicIoc M) (dyadicIoc N) F.plain G.plain ≤ 28*A.limit := by
  have hl : 0 ≤ A.limit := (A.pow _).lo
  rw [show 28*A.limit = 2*(2*(7*A.limit)) by ring]
  apply F.drop_log (A.start2.trans hf.low) (by positivity)
  intro u hu
  rw [total_comm]
  apply G.drop_log (A.start2.trans hg.low) (by positivity)
  intro v hv
  exact A.log_total hs (hg.shorten hv) (hf.shorten hu) hn hm hq

lemma broad_product (hs : A.Signal) (hf : A.Good F) (hg : A.Good G)
    (hm : A.level M) (hn : A.level N) (hq : A.middle Q) :
    total a Q (broad M) (broad N) F.plain G.plain ≤ 252*A.limit := by
  rw [show 252*A.limit = 3*(3*(28*A.limit)) by ring]
  apply broad_total (A.mid_pos (A.of_level hm)).le
  intro t ht ht'
  rw [total_comm]
  apply broad_total (A.mid_pos (A.of_level hn)).le
  intro u hu hu'
  exact plain_total hs hg hf (A.widen hn hu hu') (A.widen hm ht ht') hq

end Frame
end Conjectures.Goldbach.Maynard11over21.Single
end
