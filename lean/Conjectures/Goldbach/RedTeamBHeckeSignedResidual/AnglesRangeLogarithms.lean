import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.AnglesRangeTests
-- SPDX-License-Identifier: Apache-2.0

open Ogp01AnglesFixedProof.GLPrime.Swell Ogp01AnglesFixedProof.CurveBSD.BSD.P7 Ogp01AnglesFixedProof.CurveBSD.BSD.P7.Graph
open Ogp01AnglesFixedProof Ogp01AnglesFixedProof.CurveBSD
/- Adapted from Conjectures.Goldbach.Ogp01AnglesFixed.RangeLogarithms, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7 CurveBSD.BSD.P7.Graph

namespace Ogp01AnglesFixedProof

-- Swell.Capacity
section
/-! The precision losses grow polynomially in the order and logarithm of the modulus. -/
noncomputable section
open NumberField Finset CurveBSD.BSD P7
open scoped Matrix Classical
namespace GLPrime.Swell
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
variable {e : E →+* ℚ_[p]} {B C m k q n : ℕ} [NeZero q] {ρ : GQ →* M₂ ℚ_[p]}
variable (v : LocalBase e) [Places E] (a : Primitive ρ m) (T : Witness ρ B C m k q)

open Real
def heightC (z : ℝ) := ⌈2*z^128⌉₊

lemma log_ge_one {p : ℕ} (ho : 2 < p) : 1 ≤ log p :=
  (by linarith [Real.log_three_gt_d9] : 1 ≤ log 3).trans
    (log_le_log (by norm_num) (by exact_mod_cast (show 3 ≤ p from ho)))

variable {z : ℝ}

omit [NeZero q] in
lemma exponent (ho : 2 < p) (hq : (q:ℝ) ≤ levels z^2) : q ≤ p^heightC z := by
  have hp' := hp.out.pos
  have h : (levels z)^2 ≤ (p:ℝ)^heightC z := by
    rw [levels,← log_le_log_iff (by positivity) (by positivity),log_pow,log_exp,log_pow]
    norm_num
    exact (Nat.le_ceil _).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (log_ge_one ho))
  exact_mod_cast hq.trans h

lemma log_mod (hq : (q:ℝ) ≤ levels z^2) : log q ≤ 2*z^128 := by
  have h := log_le_log (Nat.cast_pos.mpr (NeZero.pos q)) hq
  rw [levels,log_pow,log_exp] at h
  norm_num at h
  exact h

structure Capacity (z : ℝ) (B m k : ℕ) : Prop extends Tall z where
  init : (B:ℝ) ≤ z
  cols : (dim m k:ℝ) ≤ z

namespace Capacity
variable (H : Capacity z B m k)
include H

lemma sym : ((m+1:ℕ):ℝ) ≤ z :=
  (Nat.cast_le.mpr (show m+1 ≤ dim m k from
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_add_right ..))).trans H.cols

lemma test : ((k+1:ℕ):ℝ) ≤ z :=
  (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans H.cols

lemma base : Major z (B:ℝ) 1 := .small (Nat.cast_nonneg _) H.init
lemma mm : Major z (m:ℝ) 1 :=
  .small (Nat.cast_nonneg _) ((Nat.cast_le.mpr (Nat.le_succ _)).trans H.sym)
lemma kk : Major z (k:ℝ) 1 :=
  .small (Nat.cast_nonneg _) ((Nat.cast_le.mpr (Nat.le_succ _)).trans H.test)

lemma round_bound {u : ℝ} (hu : Major z u 129) : Major z (⌈u⌉₊:ℝ) 130 :=
  ((hu.add (Major.unit z) H.ge).sub (Nat.cast_nonneg _) (Nat.ceil_lt_add_one hu.nonneg).le)

lemma depth : Major z (heightC z:ℝ) 130 := by
  have h : Major z 2 1 := .small (by norm_num) H.ge
  exact H.round_bound (h.mul (Major.self H.pos.le 128) H.pos)

lemma fee_bound : Major z (fee B m:ℝ) 4 := by
  have hm : Major z ((m+1:ℕ):ℝ) 1 := .small (by positivity) H.sym
  rw [fee,Nat.cast_mul,Nat.cast_mul,Nat.cast_add (m:=B)]
  exact (((H.base.add H.mm H.ge).mul hm H.pos).mul hm H.pos).weaken H.one (by decide)

lemma precision_bound : Major z (precision B m:ℝ) 7 := by
  rw [precision,Nat.cast_add,Nat.cast_add,Nat.cast_add]
  exact ((H.fee_bound.add (H.fee_bound.add H.fee_bound H.ge) H.ge).add H.mm H.ge).weaken H.one (by decide)

lemma loss_bound : Major z (loss B (heightC z) m k:ℝ) 135 := by
  have hk : Major z ((k+1:ℕ):ℝ) 1 := .small (by positivity) H.test
  have hc := (((Major.unit z).add H.depth H.ge).add H.kk H.ge)
  rw [loss,Nat.cast_add,fee,Nat.cast_mul,Nat.cast_mul,Nat.cast_add (m:=1+heightC z),
    Nat.cast_add (m:=1),Nat.cast_one]
  exact (((hc.mul hk H.pos).mul hk H.pos).add H.precision_bound H.ge).weaken H.one (by decide)

lemma waste_bound : (waste B (heightC z) m k:ℝ) ≤ z^150 := by
  have hd : Major z (dim m k:ℝ) 1 := .small (by positivity) H.cols
  have hm : Major z ((m+1:ℕ):ℝ) 1 := .small (by positivity) H.sym
  rw [waste,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  have h := (H.loss_bound.mul hd H.pos).add
    (H.precision_bound.mul (hm.pow 2 H.pos) H.pos) H.ge
  simpa using h.le_power H.one 150

lemma sample {d : ℕ} (hd : (d:ℝ) ≤ z) :
    Major z (sampleAt d B (heightC z) m k:ℝ) 136 := by
  rw [sampleAt,Nat.cast_add]
  exact ((Major.small (Nat.cast_nonneg _) hd).add H.loss_bound H.ge).weaken H.one (by decide)

end Capacity

end GLPrime.Swell
end
end

-- Swell.Admission
section
/-! Covering, discriminant, and basis size at the chosen scale. -/
noncomputable section
open NumberField Finset CurveBSD.BSD P7
open scoped Matrix Classical
namespace GLPrime.Swell
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
variable {e : E →+* ℚ_[p]} {B C m k q n : ℕ} [NeZero q] {ρ : GQ →* M₂ ℚ_[p]}
variable (v : LocalBase e) [Places E] (a : Primitive ρ m) (T : Witness ρ B C m k q)

open Real
variable {d M b w P : ℕ} {z S : ℝ}

lemma Major.natural {x : ℝ} {a : ℤ} (hx : Major z x a) (hz : 1 ≤ z)
    (j : ℕ) (hj : a ≤ j := by decide) : x ≤ z^j := by
  simpa using hx.le_power hz j hj

namespace Tall
variable (H : Tall z)
include H

lemma level_price (i : ℕ) (hi : i ≤ 1024 := by decide) : levels z^i ≤ priceZ z := by
  rw [levels,priceZ,← exp_nat_mul,exp_le_exp]
  exact H.step ((Nat.cast_le.mpr hi).trans (by norm_num;exact H.large)) _ _

omit [NeZero q] in
lemma q_small (hl : (P:ℝ) ≤ z) (hq : (q:ℝ) ≤ levels z^2) :
    (P:ℝ)+q ≤ priceZ z ∧ ((P:ℝ)+q)^2 ≤ priceZ z := by
  have h₁ : 2 ≤ levels z := H.ge.trans H.level
  have h₂ : 1 ≤ levels z := by linarith
  have h₃ := hl.trans (H.level.trans (le_self_pow₀ h₂ (by decide : 2 ≠ 0)))
  have hu : (P:ℝ)+q ≤ levels z ^ 3 := by
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (levels z))]
  exact ⟨hu.trans (Tall.level_price H _),(pow_le_pow_left₀ (by positivity) hu _).trans
    (by rw [← pow_mul];exact Tall.level_price H _)⟩

omit hp in
lemma charges {s j : ℝ} {r : ℤ} (ho : 2 < p)
    (hpz : log p ≤ z) (hq : (q:ℝ) ≤ levels z^2) (hs : Major z s r)
    (ht : j = 5 * s * log p + log q) :
    Major z j (max (1+r+1) 129+1) := by
  have h₁ : Major z 5 1 := .small (by norm_num) (by linarith [H.large])
  have h₂ : Major z (log p) 1 := .small (zero_le_one.trans (log_ge_one ho)) hpz
  have h₃ : Major z (log q) 129 := by
    refine ⟨log_nonneg (by exact_mod_cast (show 1 ≤ q from NeZero.pos q)),?_⟩
    rw [zpow_ofNat]
    exact (log_mod hq).trans (H.step H.ge _ _)
  rw [ht]
  exact (((h₁.mul hs H.pos).mul h₂ H.pos).add h₃ H.ge)

end Tall

namespace Capacity
variable (H : Capacity z B m k)
include H

lemma scaled (hs : 0 ≤ S) (hu : S ≤ z) :
    S^(m+1)*(m+1:ℝ) ≤ priceZ z := by
  have h := H.sym
  push_cast at h
  have hp := H.pos
  calc
    _ ≤ z^(m+1)*z := by gcongr
    _ = z^(m+1+1) := (pow_succ ..).symm
    _ ≤ priceZ z := by
      rw [priceZ,← log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp]
      have h₁ : ((m+1+1:ℕ):ℝ) ≤ z^2 := by push_cast;nlinarith [H.ge]
      have h₂ := log_nonneg H.one
      exact (mul_le_mul h₁ (show log z ≤ z by linarith [log_le_sub_one_of_pos hp]) h₂
        (sq_nonneg z)).trans (by rw [← pow_succ];exact pow_le_pow_right₀ H.one (by decide))

lemma precision_cap (hd : (d:ℝ) ≤ z) (hM : (M:ℝ) ≤ z^390) :
    Major z (width d B (heightC z) m k M:ℝ) 393 := by
  have h₁ : Major z (d:ℝ) 1 := .small (Nat.cast_nonneg _) hd
  have h₂ : Major z (M:ℝ) 390 := ⟨Nat.cast_nonneg _,by simpa using hM⟩
  have h₃ : Major z ((m+1:ℕ):ℝ) 1 := .small (by positivity) H.sym
  rw [width,Nat.cast_add,Nat.cast_add,Nat.cast_mul]
  exact (((H.sample hd).add (h₁.mul h₂ H.pos) H.ge).add h₃ H.ge).weaken H.one (by decide)

lemma cover (ho : 2 < p) (hpz : log p ≤ z) (hd : (d:ℝ) ≤ z) (hq : (q:ℝ) ≤ levels z^2) :
    (p:ℝ)^(5*sampleAt d B (heightC z) m k) * q ≤ priceZ z := by
  have hq' := NeZero.pos q
  have hp' := hp.out.pos
  rw [priceZ,← log_le_log_iff (by positivity) (exp_pos _),log_mul (by positivity)
    (by positivity),log_pow,Nat.cast_mul,log_exp]
  norm_num only [Nat.cast_ofNat]
  exact Major.natural (Tall.charges H.toTall ho hpz hq (H.sample hd) rfl) H.one _

lemma allowed (ho : 2 < p) (hpz : log p ≤ z) (hd : (d:ℝ) ≤ z) (hq : (q:ℝ) ≤ levels z^2)
    (hl : (P:ℝ) ≤ z) (hs : 0 ≤ S) (hu : S ≤ z)
    (hb : z^150 ≤ (b:ℝ)) (hM : (M:ℝ) ≤ z^390) :
    Allowed p d B (heightC z) w m k P q b M S (priceZ z) (bufferZ z) := by
  have hf := H.pos.trans_le H.toTall.price
  have ht := H.ge.trans H.top
  obtain ⟨h₁,h₂⟩ := Tall.q_small H.toTall hl hq
  refine ⟨hf,exponent ho hq,Nat.cast_le.mp (H.waste_bound.trans hb),H.cover ho hpz hd hq,
    H.scaled hs hu,h₁.trans (le_mul_of_one_le_right hf.le (by linarith)),?_⟩
  have h₃ := Major.natural (Tall.charges H.toTall ho hpz hq (H.precision_cap hd hM) rfl) H.one 400
  have h₄ := h₃.trans (H.slow 400 160)
  change _ ≤ priceZ z at h₄
  linarith only [h₂,h₄,mul_le_mul_of_nonneg_left ht hf.le]

end Capacity

end GLPrime.Swell
end
end

-- Swell.Parameters
section
/-! Realizing the graph estimates by a synchronized family of plans. -/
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
variable {ι : E →+* ℂ} {z x A K : ℝ} {w P t : ℕ}

def chargeT (t : ℕ) := 32 * (t:ℝ) + 8

structure Setting (v : LocalBase e) (ι : E →+* ℂ) (B P : ℕ) (z A K : ℝ)
    : Prop extends Tall z where
  odd : 2 < p
  field : (deg E:ℝ) ≤ z
  value : (v.radix.q:ℝ) ≤ z
  localDegree : (v.d:ℝ) ≤ z
  init : (B:ℝ) ≤ z
  cut : (P:ℝ) ≤ z
  slack : v.radix.balancer.C^2 ≤ z
  gaussian : moment ≤ z
  chart : ‖(Arch.coords E).toContinuousLinearMap‖ ≤ z
  reverse : ‖(Arch.coords E).symm.toContinuousLinearMap‖ ≤ z
  basis : (∑ i, ‖embed (intBasis E i)‖) + 1 ≤ z
  apron : apron E ≤ z
  form : sizeFactor v ι ≤ z
  cost : A ≤ z
  rate : K ≤ z

structure Project (v : LocalBase e) (ι : E →+* ℂ) (B P w m t : ℕ) (z A K : ℝ)
    : Prop extends Setting v ι B P z A K where
  cols : (dim m (2*t):ℝ) ≤ z
  height : 8 + degree w m ≤ z
  width : chargeT t ≤ z
  power : 8 ≤ slope (deg E) w m * t

variable {v : LocalBase e}
namespace Project
variable (H : Project v ι B P w m t z A K)
include H

lemma capacity : Capacity z B m (2*t) := ⟨H.toTall,H.init,H.cols⟩

omit H in
lemma p_base : p ≤ v.radix.q := by
  rw [v.q]
  exact Nat.le_self_pow v.pos.ne' _

lemma q_low : 1 ≤ log v.radix.q := log_ge_one (H.odd.trans_le (p_base (v:=v)))
lemma q_high : log v.radix.q ≤ z :=
  (by linarith [log_le_sub_one_of_pos (zero_lt_one.trans v.radix.one_lt_real)] :
    log v.radix.q ≤ (v.radix.q:ℝ)).trans H.value

lemma p_high : log p ≤ z :=
  (log_le_log (Nat.cast_pos.mpr hp.out.pos) (Nat.cast_le.mpr (p_base (v:=v)))).trans H.q_high

lemma order : (t:ℝ) ≤ z := by
  have ht := H.width
  unfold chargeT at ht
  linarith [Nat.cast_nonneg (α:=ℝ) t]

lemma positive : 0 < t := by
  by_contra! h
  have h' := H.power
  rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero] at h'
  norm_num at h'

lemma enough : 1 ≤ z * slope (deg E) w m := by
  linarith [H.power,mul_le_mul_of_nonneg_left H.order (slope_pos (deg E) w m).le]

lemma upper (G : Window z x) : log x/log v.radix.q ≤ z^384 :=
  (div_le_self (log_nonneg G.x_one) H.q_low).trans G.upper

lemma lower (G : Window z x) : z^380 ≤ log x/log v.radix.q := by
  rw [le_div_iff₀ v.radix.log_pos]
  have hp := H.pos
  exact (mul_le_mul_of_nonneg_left H.q_high (by positivity)).trans
    (by rw [← pow_succ];exact (pow_le_pow_right₀ H.one (by decide : 380+1 ≤ 383)).trans G.log_low)

def point (H : Project v ι B P w m t z A K) (G : Window z x) : Point v.radix where
  x := x
  b := bufferZ z
  large := H.value.trans G.z_x
  cap := H.ge.trans H.top
  score := (H.upper G).trans (H.slow 384 256)

abbrev plan (H : Project v ι B P w m t z A K) (G : Window z x) (i : Fin (2*t+1)) : Plan :=
  program v ι w B (heightC z) m (H.point G) i

lemma shapeK (G : Window z x) (i : Fin (2*t+1)) :
    (H.plan G i).K = 8 + degree w m := by
  rw [Plan.K]
  exact congrArg (8+·) (Finset.sup'_const (s:=Finset.univ) Finset.univ_nonempty (degree w m))

lemma ample (G : Window z x) (i : Fin (2*t+1)) :
    Ample (H.plan G i) 0 z (budgetZ z) := by
  have h₀ : Sizes (H.plan G i) 0 z :=
    ⟨H.large,H.cols,(H.shapeK G i).le.trans H.height,H.field,H.q_high,H.q_low,
      H.apron,H.capacity.waste_bound,H.lower G,H.slow 200 256,(log_exp _).le⟩
  have h₁ : EnergySizes (H.plan G i) 0 z := ⟨h₀,H.gaussian,H.chart,H.reverse⟩
  exact ⟨h₁,H.slack,H.basis,H.base_budget,H.toTall.cost,G.gain H.enough,
    G.range (slope_le ..),rfl,rfl⟩

end Project

end GLPrime.Swell
end
end

-- Swell.Prepared
section
/-! Precision and exclusion for each choice of the active test row. -/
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

lemma b_low (i : Fin (2*t+1)) :
    z^150 ≤ ((H.plan G i).b 0:ℝ) := by
  have hl := (H.ample G i).pay_width rfl
  refine le_trans ?_ hl
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8),mul_comm]
  exact (H.step (by linarith [H.large]) _ 380).trans (H.lower G)

lemma m_high (i : Fin (2*t+1)) :
    ((H.plan G i).M 0:ℝ) ≤ z^390 := by
  let Z := H.plan G i
  have F := H.ample G i
  have h₁ : Major z Z.σ 1 := .small Z.σ_pos.le (Z.σ_lt.le.trans H.one)
  have h₂ : Major z (deg Z.E:ℝ) 1 := .small (Nat.cast_nonneg _) F.field
  have h₃ : Major z Z.K 1 := .small (by linarith [Z.K_ge]) F.width
  have h₄ : Major z (Z.score 0) 384 := ⟨(Z.score_pos 0).le,by rw [zpow_ofNat];exact H.upper G⟩
  exact (Z.M_bound 0).trans (Major.natural ((h₁.add (h₂.mul h₃ H.pos) H.ge).mul h₄ H.pos) H.one _)

lemma valid (hq : (q:ℝ) ≤ levels z^2) (i : Fin (2*t+1)) :
    let Z := H.plan G i
    Allowed p v.d B (heightC z) w m (2*t) P q (Z.b 0) (Z.M 0)
      (sizeFactor v ι) (priceZ z) (bufferZ z) :=
  H.capacity.allowed H.odd H.p_high H.localDegree hq H.cut
    (by linarith [sizeFactor_ge v ι]) H.form (H.b_low G i) (H.m_high G i)

lemma clear (hk : 0 < K) (i : Fin (2*t+1)) :
    Clearance (H.plan G i) 0 (chargeT t) (priceZ z) (budgetZ z) A K
      (budgetZ z^2) (3*chargeT t) (z^20) (z^(-5:ℤ)) (wage (1/8) i)
      (fun _ => degree w m - 1/8) := by
  have hc : 1 ≤ chargeT t := by unfold chargeT;linarith [Nat.cast_nonneg (α:=ℝ) t]
  refine (H.ample G i).clearance H.cost hk H.rate hc H.width (H.width.trans H.price)
    H.price_budget rfl (cost E w m) ((H.point G).allocated i 0) ?_ ?_
  · intro j hj
    change 0 < (H.point G).digits i 0 j at hj
    unfold Point.digits at hj
    split at hj
    · rename_i h
      simp [wage,h]
    · exact False.elim ((lt_irrefl _) hj)
  · intro j hj
    let s := H.point G
    change (s.digits i 0 j:ℝ) ≤ 1/8 * s.ticks 0
    have ht := s.ticks_pos 0
    unfold Point.digits
    split
    · exact Nat.floor_le (by positivity)
    · simp only [Nat.cast_zero]
      positivity

end Project
end GLPrime.Swell
end
end

-- Swell.Combine
section
/-! The quantitative test bound after all arithmetic and geometric choices. -/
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

lemma logs :
    z^256 + z^160 + degree w m * z^256 + t * log 16 ≤ log x := by
  have hz := H.pos
  have h₁ := pow_le_pow_right₀ H.one (by decide : 160 ≤ 256)
  have h₂ : degree w m * z^256 ≤ z^257 :=
    H.step (by linarith [H.height]) _ _
  have h₃ : (t:ℝ)*log 16 ≤ z^257 := by
    have hl := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)
    refine (mul_le_mul_of_nonneg_left
      (show log 16 ≤ z^256 by linarith [H.large,H.rises 256]) (Nat.cast_nonneg _)).trans ?_
    exact H.step H.order _ _
  linarith [H.step H.one 256 257,H.step (show (4:ℝ) ≤ z by linarith [H.large]) 257 383,G.log_low]

lemma remainder :
    ((bufferZ z * x) * (priceZ z * (bufferZ z * x) ^ degree w m)) *
      (16 / x ^ slope (deg E) w m)^t ≤ x ^ (degree w m - 1/8 - 2) := by
  have hx := G.xp
  have hl := log_nonneg G.x_one
  have he := mul_le_mul_of_nonneg_right H.power hl
  have hb : 0 < bufferZ z := exp_pos _
  have hp' : 0 < priceZ z := exp_pos _
  have hy := mul_pos hb hx
  rw [← log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul hy.ne' (by positivity),
    Real.log_mul hp'.ne' (by positivity), Real.log_rpow hy,Real.log_mul hb.ne' hx.ne',
    Real.log_pow,Real.log_div (by norm_num) (by positivity), Real.log_rpow hx,Real.log_rpow hx,
    bufferZ,priceZ,log_exp,log_exp]
  linarith only [H.logs G,he,hl]

lemma radius : 4 ≤ x ^ slope (deg E) w m := by
  have hb : 4 ≤ bufferZ z := by linarith [H.large,H.top]
  exact hb.trans ((Real.self_le_rpow_of_one_le (by linarith)
    (show 1 ≤ 100*z by linarith [H.large])).trans (G.gain H.enough))

lemma support : exp (chargeT t + 1) * x ≤ bufferZ z * x := by
  have h₂ : chargeT t + 1 ≤ z^256 :=
    (by linarith [H.width,H.one] : chargeT t + 1 ≤ 2*z).trans (by simpa using H.step H.ge 1 256)
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr h₂) G.xp.le

lemma ready (hk : 0 < K) (hq : (q:ℝ) ≤ levels z^2) :
    Ready v ι w B (heightC z) m P q t (H.point G) (bufferZ z*x)
      (chargeT t) (priceZ z) (budgetZ z) A K (budgetZ z^2)
      (3*chargeT t) (z^20) (z^(-5:ℤ)) :=
  ⟨by unfold chargeT;linarith [Nat.cast_nonneg (α:=ℝ) t],by unfold chargeT;linarith,
   H.radius G,H.support G,H.remainder G,H.valid G hq,H.clear G hk⟩

lemma bound {f : ℕ → ℂ} (L : Origin ρ e ι f w B P) (hb : Barrier A K)
    (hk : 0 < K) (hm : 0 < m) (hq : (q:ℝ) ≤ levels z^2) (b : ℕ)
    {δ y : ℝ} (hd : δ ≤ 1/4) (hp' : 0 ≤ δ) (hl : 1/2 ≤ y) (hy : y ≤ 2) :
    ‖standardSum f m P q b t x (bufferZ z*x) δ y‖ ≤
      bufferZ z * x ^ (degree w m - 1/8) := by
  have hs : 0 ≤ sizeFactor v ι := by linarith [sizeFactor_ge v ι]
  have ht := H.capacity.scaled hs H.form
  have hu : sizeFactor v ι ^ (m+1) ≤ bufferZ z :=
    (le_mul_of_one_le_right (by positivity) (by simp : 1 ≤ (m:ℝ)+1)).trans
      (ht.trans H.price_top)
  exact (response_bound v (H.point G) L hb hm H.positive (H.ready G hk hq) hd hp' hl hy b).trans
    (mul_le_mul_of_nonneg_right hu (rpow_nonneg G.xp.le _))

end Project
end GLPrime.Swell
end
end

end Ogp01AnglesFixedProof
end SignedDelta
