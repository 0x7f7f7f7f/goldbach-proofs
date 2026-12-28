import Conjectures.Goldbach.Ogp06LocalLaw.Invert.Actual
import Conjectures.Goldbach.Ogp01Holomorphic.Local22
import Conjectures.Goldbach.Ogp01Holomorphic.Local23
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.RingTheory.PowerSeries.Derivative
-- SPDX-License-Identifier: Apache-2.0
-- Includes adaptations of Goldbach-Proofs and OpenAI math 0364b3e06d for v4.36.
-- Dwork.Periods
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW
open R44 R40.PAdic R45 R47
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def mult (p : ℕ) := if p = 2 then 4 else if p = 3 then 3 else 1
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def margin (p : ℕ) := if p ≤ 3 then 200 else 0
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def inner (p : ℕ) := if p = 2 then 44 else if p = 3 then 70 else 105
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def outer (p : ℕ) := if p = 2 then 46 else if p = 3 then 72 else 115
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem mult_pos (p : ℕ) : 0 < mult p := by unfold mult;split_ifs <;> decide
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem inner_le (p : ℕ) : 44 ≤ inner p ∧ inner p ≤ 105 ∧ inner p + 2 ≤ outer p ∧
    outer p ≤ 115 := by
  unfold inner outer
  split_ifs <;> omega
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem room (p : ℕ) (hp : p.Prime) : outer p ≤ 24 * p := by
  have h := hp.two_le
  have : p ≠ 4 := by intro e;subst p;exact (by decide : ¬Nat.Prime 4) hp
  unfold outer
  split_ifs <;> omega
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def wave (p : ℕ) (j : ℤ) : ℕ :=
  if p = 2 then
    if j % 4 = 0 then 80 else if j % 4 = 1 then 0 else if j % 4 = 2 then 60 else 20
  else if p = 3 then
    if j % 3 = 0 then 64 else if j % 3 = 1 then 0 else 32
  else 0
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def credit (p : ℕ) (j : ℤ) : ℕ :=
  if p = 2 then
    if j % 4 = 0 then 200 else if j % 2 = 0 then 100 else 0
  else if p = 3 then
    if j % 3 = 0 then 200 else 0
  else 0
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def bias (p a : ℕ) (f : Bool) (j : ℤ) :=
  if f then wave p j + 101 else wave p (j+1) + a
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem wave_bound (p : ℕ) (j : ℤ) :
    wave p j ≤ 80 ∧ (3 < p → wave p j = 0) := by
  unfold wave
  split_ifs <;> omega
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem wave_period (p : ℕ) (j : ℤ) : wave p (j + mult p) = wave p j := by
  unfold wave mult
  split_ifs <;> norm_num at * <;> omega
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem wave_add (p : ℕ) (j : ℤ) {d : ℕ} (h : mult p ∣ d) :
    wave p (j+d) = wave p j := by
  obtain ⟨d,rfl⟩ := h
  induction d with
  | zero => simp
  | succ d ih => rw [Nat.mul_succ,Nat.cast_add,← add_assoc,wave_period,ih]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem bias_bound {p a : ℕ} (ha : a ≤ 115) (f : Bool) (j : ℤ) :
    bias p a f j ≤ 195 := by
  have := wave_bound p j
  have := wave_bound p (j+1)
  unfold bias
  split <;> omega
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem bias_add (p a : ℕ) (f : Bool) (j : ℤ) {d : ℕ} (h : mult p ∣ d) :
    bias p a f (j+d) = bias p a f j := by
  simp only [bias,wave_add p j h,add_right_comm j (d:ℤ) 1,wave_add p (j+1) h]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem bias_shift (p a : ℕ) (j : ℤ) {d : ℕ} (h : ∃ l, d = l + 1 ∧ mult p ∣ l) :
    bias p a true (j+d) + a = bias p a false j + 101 := by
  obtain ⟨l,rfl,e⟩ := h
  simp only [Nat.cast_add,Nat.cast_one,add_right_comm j (l:ℤ) 1,← add_assoc,
    wave_add p (j+1) e,bias,Bool.false_eq_true,ite_false,ite_true]
  rw [add_right_comm]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem vertical_credit {p a : ℕ} (ha : inner p ≤ a) (j : ℤ) :
    bias p a true j + 1 ≤ bias p a false j + credit p j := by
  simp only [bias,ite_true,Bool.false_eq_true,ite_false]
  unfold inner at ha
  unfold wave credit
  by_cases e : p = 2
  · subst p
    norm_num at ha ⊢
    split_ifs <;> omega
  by_cases g : p = 3
  · subst p
    norm_num at ha ⊢
    split_ifs <;> omega
  simp [e,g] at ha ⊢
  omega
end GLPrime.DW
end
end
-- Dwork.Credit
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW
open R44 R40.PAdic R45 R47
variable {p : ℕ} [hp : Fact p.Prime] [Mesh p] (D : Scale p)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem p_inverse :
    ‖(p:ℂ_[p])‖ * baseFine D ^ (100*(p-1)*pitch p) = 1 := by
  rw [D.norm_p,mul_right_comm,pow_mul,← mul_pow,Scale.w,unit_pi,one_pow]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem p_upper (j : ℤ) (n : ℕ) (h : (p:ℤ)^n ∣ j) :
    ‖(j:ℂ_[p])‖ * baseFine D ^ (100*(p-1)*n*pitch p) ≤ 1 := by
  obtain ⟨y,rfl⟩ := h
  rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast,norm_mul,norm_pow,mul_right_comm _ n,
    pow_mul,mul_right_comm,← mul_pow,p_inverse,one_pow,one_mul]
  exact IsUltrametricDist.norm_intCast_le_one _ _
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem p_economy (j : ℤ) :
    ‖(j:ℂ_[p])‖ * baseFine D ^ (credit p j*pitch p) ≤ 1 := by
  by_cases h : p = 2
  · subst p
    simp only [credit,ite_true]
    split
    next u => exact p_upper D j 2 (by norm_num;omega)
    split
    next u => exact p_upper D j 1 (by rw [pow_one];omega)
    rw [zero_mul,pow_zero,mul_one]
    exact IsUltrametricDist.norm_intCast_le_one _ _
  by_cases h' : p = 3
  · subst p
    simp only [credit,ite_eq_right h,ite_true]
    split
    next u => exact p_upper D j 1 (by rw [pow_one];omega)
    rw [zero_mul,pow_zero,mul_one]
    exact IsUltrametricDist.norm_intCast_le_one _ _
  rw [credit,ite_eq_right h,ite_eq_right h',zero_mul,pow_zero,mul_one]
  exact IsUltrametricDist.norm_intCast_le_one _ _
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem multiple_economy (j : ℕ) (e : mult p ∣ j) :
    ‖(j:ℂ_[p])‖ * baseFine D ^ (margin p*pitch p) ≤ 1 := by
  by_cases u : p ≤ 3
  · have a := hp.out.two_le
    rw [margin,ite_eq_left u]
    have r : credit p j = 200 := by
      interval_cases p <;> norm_num [mult,credit] at * <;> (try split_ifs) <;> omega
    rw [← r,← Int.cast_natCast]
    exact p_economy D _
  rw [margin,ite_eq_right u,zero_mul,pow_zero,mul_one]
  exact IsUltrametricDist.norm_natCast_le_one _ _
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem toe_economy (j : ℕ) (e : mult p ∣ j) :
    ‖D.pi*(j:ℂ_[p])‖ * baseFine D ^ ((100 + margin p)*pitch p) ≤ 1 := by
  rw [norm_mul,add_mul,pow_add,mul_mul_mul_comm,unit_pi,one_mul]
  exact multiple_economy D j e
end GLPrime.DW
end
end
-- Dwork.Parameters
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW
open R44 R40.PAdic R45 R47
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
structure Tune where
  p : ℕ
  prime : p.Prime
  S : ℕ
  K : ℕ
  U : ℕ
  V : ℕ
  L : ℕ
  Upos : 0 < U
  Vpos : 0 < V
  Lpos : 0 < L
  Sunit : ¬p ∣ S
  Kunit : ¬p ∣ K
  Sstep : ∃ t, S = t+1 ∧ mult p ∣ t
  Kstep : ∃ t, K = t+1 ∧ mult p ∣ t
  ruleS : U*S = inner p*L
  ruleK : V*K = outer p*L
  tinyU : U*mult p ≤ L
  tinyV : V*mult p ≤ L
namespace Tune
variable (T : Tune)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem Spos : 0 < T.S := by obtain ⟨_,e,_⟩ := T.Sstep;omega
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem Kpos : 0 < T.K := by obtain ⟨_,e,_⟩ := T.Kstep;omega
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem Kgt : mult T.p < T.K := by
  have u := inner_le T.p
  have g := T.Lpos
  by_contra! h
  have v := (Nat.mul_le_mul_left T.V h).trans T.tinyV
  rw [T.ruleK] at v
  exact (lt_of_lt_of_le (by omega : T.L < 46*T.L)
    (Nat.mul_le_mul_right T.L (by omega : 46 ≤ outer T.p))).not_ge v
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def aux (p d : ℕ) := mult p * (p * (d+1)) + 1
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem aux_unit (p d : ℕ) (hp : p.Prime) : ¬ p ∣ aux p d := by
  intro h
  have b : p ∣ mult p * (p * (d+1)) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  exact hp.not_dvd_one ((Nat.dvd_add_right b).mp h)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem aux_lower (p d : ℕ) (hp : p.Prime) : d ≤ aux p d := by
  have := Nat.le_mul_of_pos_left (d+1) hp.pos
  have := Nat.le_mul_of_pos_left (p*(d+1)) (mult_pos p)
  unfold aux
  omega
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem large (p : ℕ) (hp : p.Prime) (d : ℕ) :
    ∃ T : Tune, T.p = p ∧ T.U * d ≤ T.L ∧ d ≤ T.L := by
  let S := aux p (inner p * (d + mult p))
  let K := aux p (outer p * mult p)
  have hs : inner p * (d + mult p) ≤ S := aux_lower p _ hp
  have hk : outer p * mult p ≤ K := aux_lower p _ hp
  have hi := inner_le p
  have hi' : 0 < inner p := by omega
  have ho : 0 < outer p := by omega
  have hm := mult_pos p
  have u : 0 < S := lt_of_lt_of_le (by positivity) hs
  have v : 0 < K := lt_of_lt_of_le (by positivity) hk
  have tu : inner p*K*mult p ≤ S*K := by
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans hs)
  have tv : outer p*S*mult p ≤ S*K := by
    rw [mul_comm (outer p),mul_assoc]
    exact Nat.mul_le_mul_left _ hk
  refine ⟨⟨p,hp,S,K,inner p*K,outer p*S,S*K,by positivity,by positivity,by positivity,
    aux_unit p _ hp,aux_unit p _ hp,⟨_,rfl,dvd_mul_right _ _⟩,⟨_,rfl,dvd_mul_right _ _⟩,
    by ring,by ring,tu,tv⟩,rfl,?_,?_⟩
  · change inner p*K*d ≤ S*K
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans hs)
  change d ≤ S*K
  exact le_trans (Nat.le_add_right _ _) ((Nat.le_mul_of_pos_left _ hi').trans
    (hs.trans (Nat.le_mul_of_pos_right _ v)))
end Tune
end GLPrime.DW
end
end
-- Dwork.Base
section
noncomputable section
open R44 R45 R47 R40.PAdic Finset Filter Topology
namespace GLPrime.DW
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
structure Spec where
  Axis : Type
  Seed : Type
  axF : Fintype Axis
  axD : DecidableEq Axis
  sdF : Fintype Seed
  sdD : DecidableEq Seed
  home : Seed → Axis → ℕ
  band : (Axis → ℤ) → Prop
  T : Tune
  cost : ∀ j, @load Axis axF (fun _ => T.U) (home j) ≤ T.L
  stable : ∀ (u : Axis → ℤ) j, band u ↔ band (shove u (home j))
  close : ∀ (p : ℕ), p.Prime → p = T.p → ∀ {a : Seed → ℕ} {u v : Axis → ℤ},
    @Step Axis Seed sdF home p a u v → (band u ↔ band v)
  anchor : Axis
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
instance (Ω : Spec) : Fintype Ω.Axis := Ω.axF
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
instance (Ω : Spec) : DecidableEq Ω.Axis := Ω.axD
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
instance (Ω : Spec) : Fintype Ω.Seed := Ω.sdF
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
instance (Ω : Spec) : DecidableEq Ω.Seed := Ω.sdD
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def flat (Ω : Spec) : Region Ω.Axis := allowable (fun _ => false)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
abbrev Small (Ω : Spec) := Key (flat Ω)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def core (Ω : Spec) : Region Ω.Axis := fun f u => flat Ω f u ∧ Ω.band u
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
abbrev Tile (Ω : Spec) := Key (core Ω)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
abbrev Blocks (Ω : Spec) (k : ℕ) := Fin (k+1) × Ω.Axis
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
abbrev Big (Ω : Spec) (k : ℕ) := Option (Blocks Ω k)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
abbrev Term (Ω : Spec) (k : ℕ) :=
  (Fin (k+1) × Ω.Seed) ⊕ Blocks Ω k ⊕ (Fin k × Ω.Axis) ⊕ Unit
variable {Ω : Spec} {k p : ℕ}
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def forget (x : Tile Ω) : Small Ω := ⟨x.face,x.pos,x.valid.1⟩
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def inside (i : Fin (k+1)) (v : Ω.Axis) : Big Ω k := some (i,v)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def torus : Big Ω k → Bool := Option.isNone
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def gain : Big Ω k → ℕ
  | none => Ω.T.V
  | some _ => Ω.T.U
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def tie (i : Fin k) (v : Ω.Axis) : Big Ω k → ℕ :=
  atom none (mult Ω.T.p) + atom (inside i.castSucc v) (mult Ω.T.p) + atom (inside i.succ v) (mult Ω.T.p)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def amp : Term Ω k → Big Ω k → ℕ
  | .inl (i,j) => spread (inside i) (Ω.home j)
  | .inr (.inl v) => atom none (mult Ω.T.p)+atom (some v) Ω.T.S
  | .inr (.inr (.inl (i,v))) => tie i v
  | .inr (.inr (.inr _)) => atom none Ω.T.K
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
abbrev BigKey (Ω : Spec) (k : ℕ) := Key (allowable (@torus Ω k))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
structure Valid (Ω : Spec) (p : ℕ) [Mesh p] : Prop where
  char : p = Ω.T.p
  size : pitch p = Ω.T.L
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem Valid.two [Mesh p] (h : Valid Ω p) : 2 ≤ p :=
  h.char.symm ▸ Ω.T.prime.two_le
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def Divisible (Ω : Spec) := ∀ j i, mult Ω.T.p ∣ Ω.home j i
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def targetRate : Big Ω k → ℕ
  | none => outer Ω.T.p
  | some _ => inner Ω.T.p
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def correction (x : BigKey Ω k) :=
  (∑ i, bias Ω.T.p (targetRate i) (x.face i) (x.pos i)) * Ω.T.L
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem correction_bound (x : BigKey Ω k) :
    correction x ≤ (Fintype.card (Big Ω k)*195)*Ω.T.L := by
  apply Nat.mul_le_mul_right
  apply le_trans (b:=∑ _i : Big Ω k, (195:ℕ)) _ (by simp)
  apply sum_le_sum
  intro i _
  apply bias_bound
  have t := inner_le Ω.T.p
  cases i <;> simp [targetRate] <;> omega
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem amp_cost (j : Term Ω k) : load gain (amp j) ≤ Ω.T.p*(24*Ω.T.L) := by
  have l := inner_le Ω.T.p
  have b := Nat.mul_le_mul_right Ω.T.L l.2.2.1
  rw [add_mul] at b
  have a := Nat.mul_le_mul_right Ω.T.L (room Ω.T.p Ω.T.prime)
  rw [mul_comm 24,mul_assoc] at a
  apply le_trans _ a
  have g := Nat.mul_le_mul_right Ω.T.L l.1
  have v := Ω.T.tinyV
  have u := Ω.T.tinyU
  rcases j with ⟨i,j⟩|(t|(⟨i,v'⟩|_))
  · rw [amp,spread_load]
    exact (Ω.cost _).trans (by omega)
  · simp [amp,load_add,load_atom,gain,Ω.T.ruleS]
    omega
  · simp [amp,tie,inside,load_add,load_atom,gain]
    omega
  simp [amp,load_atom,gain,Ω.T.ruleK]
variable [Mesh p]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def machine (k : ℕ) (h : Valid Ω p) :
    ChartFine p (allowable (@torus Ω k)) (@amp Ω k) where
  r := gain
  positive := by intro i;cases i;exact Ω.T.Vpos;exact Ω.T.Upos
  step := allowed _ _ (by have := h.two;omega)
  price := by
    intro j
    rw [h.size]
    exact (amp_cost j).trans_eq (congrArg (· * (24*Ω.T.L)) h.char.symm)
  large := h.two
  bonus := correction
  cap := Fintype.card (Big Ω k)*195*Ω.T.L
  bounded := correction_bound
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def plain (h : Valid Ω p) : ChartFine p (flat Ω) Ω.home where
  r := fun _ => 1
  positive := fun _ => by decide
  step := allowed _ _ (by have := h.two;omega)
  price := by
    intro j
    have b : load (fun _ => 1) (Ω.home j) ≤ load (fun _ => Ω.T.U) (Ω.home j) :=
      sum_le_sum fun v _ => Nat.mul_le_mul_right _ Ω.T.Upos
    rw [h.size]
    have u := h.two
    exact b.trans ((Ω.cost _).trans ((Nat.le_mul_of_pos_left _ (by decide : 0<24)).trans
      (Nat.le_mul_of_pos_left _ (by omega))))
  large := h.two
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem core_ready : Ready (core Ω) Ω.home := by
  have l := affine_ready (fun _ : Ω.Axis => false) Ω.home
  exact ⟨fun i h e => ⟨l.keep i h.1 e,h.2⟩,
    fun i j h e => ⟨l.grow i j h.1 e,(Ω.stable _ _).mp h.2⟩⟩
variable [hp : Fact p.Prime]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def curveChart (h : Valid Ω p) : ChartFine p (core Ω) Ω.home where
  r := (plain h).r
  positive := (plain h).positive
  price := (plain h).price
  step := fun {_ _ _ _} x e =>
    ⟨allowed _ _ hp.out.pos x.1 e,(Ω.close p hp.out h.char e).mp x.2⟩
  large := h.two
end GLPrime.DW
end
-- Dwork.Sheets
section
namespace GLPrime.DW
open R44 R40.PAdic Finset Filter Topology
open R45 hiding Axis Seed home Blocks Big Term inside torus gain tie amp home_cost amp_cost machine BigKey depth depth_step falls big_pushes elevate
open R46 (pick rule_oneFine has_readFine rawCut raw_limitFine)
open R47 hiding band_shove core_ready curve_link wide_link
open R48 (High CycleFine high_getFine diff_nullFine direct_zero)
section
noncomputable section
variable {Ω : Spec}
open R40.PAdic.Scale R28Linear
variable {F : Type} [Field F] {k p : ℕ}
variable [hp : Fact p.Prime] [Mesh p] (h : Valid Ω p) (D : R40.PAdic.Scale p)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def depth (x : BigKey Ω k) := (-x.pos none).toNat
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem depth_step {u n p : ℕ} (hp : 2 ≤ p) (a b : ℤ)
    (e : a+(u:ℤ) = (p:ℤ)*b) (x : (-a).toNat ≤ n+1) : (-b).toNat ≤ n := by
  by_contra y
  have l : b ≤ -((n:ℤ)+1) := by omega
  have e1 : (p:ℤ)*b ≤ 2*b :=
    mul_le_mul_of_nonpos_right (by omega) (by omega)
  omega
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem falls (a : Term Ω k → ℕ) (i j : BigKey Ω k) (n : ℕ)
    (g : (((machine k h).packet D).flow.rule 1 a).hit i j)
    (e : depth i ≤ n+1) : depth j ≤ n :=
  depth_step hp.out.two_le _ _
    ((((machine k h).first D a i j).mp g).2 none) e
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem big_pushes (k : ℕ) : Pushes ((machine k h).frob D) depth :=
  ((machine k h).packet D).masked_pushes (falls h D) adjusted
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem elevate {x : Box ℂ_[p] (BigKey Ω k)} {z : ℂ_[p]} (hz : z ≠ 0)
    (b : Hidden depth ((machine k h).frob D x-z • x) 0) :
    ∃ u : Box ℂ_[p] (BigKey Ω k), Hidden depth u 0 ∧ (machine k h).frob D (x+u)=z • (x+u) :=
  (big_pushes h D k).lift ((machine k h).tight D) hz b
end
end
section
noncomputable section
variable {Ω : Spec}
variable {p k d : ℕ}
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def panel (x : BigKey Ω k) (a : Fin (k+1)) : (Small Ω) where
  face v := x.face (inside a v)
  pos v := x.pos (inside a v)
  valid v := x.valid (inside a v)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def bind (f : Bool) (t : ℤ) (x : Fin (k+1) → (Small Ω)) : BigKey Ω k where
  face := fun y => match y with
    | none => f
    | some (a,v) => (x a).face v
  pos := fun y => match y with
    | none => t
    | some (a,v) => (x a).pos v
  valid := by
    rintro (_ | ⟨a,v⟩)
    · exact Or.inl rfl
    exact (x a).valid v
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem panel_bind (f : Bool) (t : ℤ) (x : Fin (k+1) → (Small Ω)) (a : Fin (k+1)) :
    panel (bind f t x) a=x a := Key.ext rfl rfl
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem panel_weight (x : BigKey Ω k) :
    (∑ i, degree (fun _ => 1) (panel x i)) ≤ degree gain x := by
  simp only [degree,level,panel]
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  apply le_trans _ (Nat.le_add_left _ _)
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro v _
  exact Nat.mul_le_mul_right _ Ω.T.Upos
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem panel_toll (x : BigKey Ω k) (e : x.face none=true) (K : Type) [Field K] (p : ℕ) :
    toll K p x.face = ∏ i, toll K p (panel x i).face := by
  rw [toll,Fintype.prod_option,Fintype.prod_prod_type,e,ite_eq_left rfl,one_mul]
  rfl
end
end
section
noncomputable section
variable {Ω : Spec}
variable {p k d : ℕ}
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
abbrev Extra (Ω : Spec) (k : ℕ) := Blocks Ω k ⊕ (Fin k × Ω.Axis) ⊕ Unit
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
abbrev Columns (Ω : Spec) (k : ℕ) (T : Type) := Fin (k+1) → Ω.Seed → T
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def merge {T : Type} (o : T) (x : Columns Ω k T) : Term Ω k → T
  | .inl (i,j) => x i j
  | .inr _ => o
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem merge_inj {T : Type} (o : T) : Function.Injective (merge (Ω:=Ω) (k:=k) o) := by
  intro x y h
  funext i j
  exact congrFun h (.inl (i,j))
open Classical in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem merge_sum {A : Type} [AddCommMonoid A]
    {T : Type} [Fintype T] (o : T) (f : (Term Ω k → T) → A)
    (h : ∀ x : Term Ω k → T, (∃ j : Extra Ω k, x (.inr j) ≠ o) → f x=0) :
    ∑ x : Term Ω k → T, f x=∑ x : Columns Ω k T, f (merge o x) := by
  classical
  rw [← sum_image (merge_inj o).injOn]
  symm
  apply sum_subset (subset_univ _)
  intro x _ hx
  apply h
  by_contra! m
  refine hx (mem_image.mpr ⟨fun i j => x (.inl (i,j)),mem_univ _,?_⟩)
  funext j
  cases j with
  | inl => rfl
  | inr j => exact (m j).symm
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem inside_eq (i j : Fin (k+1)) (v : Ω.Axis) (a : Ω.Seed) :
    amp (.inl (i,a)) (inside j v) = if i=j then Ω.home a v else 0 := by
  rw [amp]
  split
  next h =>
    subst j
    apply spread_at
    intro u r e
    simpa [inside] using e
  next h =>
    apply spread_off
    intro b
    simp [inside,Ne.symm h]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem free_none (a : Fin (k+1) × Ω.Seed) : amp (.inl a) none=0 := by
  rw [amp]
  exact spread_off _ _ (by simp [inside])
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem extra_pos (j : Extra Ω k) : 0 < amp (.inr j) none := by
  rcases j with v|(⟨i,w⟩|_)
  · simp [amp,atom,mult_pos]
  · simp [amp,tie,atom,inside,mult_pos]
  simp [amp,atom,Ω.T.Kpos]
end
end
section
noncomputable section
variable {Ω : Spec}
variable {p k d : ℕ}
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem none_move (a : Columns Ω k ℕ) : move amp (merge 0 a) none=0 := by
  rw [move,Fintype.sum_sum_type]
  simp only [free_none,merge,zero_mul,mul_zero,sum_const_zero,add_zero]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem inside_move (a : Columns Ω k ℕ) (i : Fin (k+1)) (v : Ω.Axis) :
    move amp (merge 0 a) (inside i v)=move Ω.home (a i) v := by
  rw [move,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [merge,inside_eq,ite_mul,zero_mul,mul_zero,sum_const_zero,add_zero]
  rw [sum_eq_single i]
  · simp [move]
  · intro j _ e
    simp [e]
  simp
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem extra_move (a : Term Ω k → ℕ) (u : ∃ j : Extra Ω k, a (.inr j) ≠ 0) :
    0 < move amp a none := by
  obtain ⟨j,hj⟩ := u
  exact lt_of_lt_of_le (Nat.mul_pos (extra_pos j) (Nat.pos_of_ne_zero hj))
    (single_le_sum (f:=fun t => amp t none * a t) (fun _ _ => Nat.zero_le _) (mem_univ _))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem piece_merge [Fact p.Prime] [Mesh p] (D : Scale p) (a : Columns Ω k ℕ) :
    piece D (merge 0 a)=∏ i, piece D (a i) := by
  rw [piece,Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp [merge,digit_zero,piece]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem expand_merge (o : Fin d) (h : o.val=0) (a : Columns Ω k (Fin d)) :
    expand (merge o a)=merge 0 (fun i => expand (a i)) := by
  funext j
  cases j
  · rfl
  exact h
end
end
section
noncomputable section
variable {Ω : Spec}
variable {p k d : ℕ}
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def frontier (x : BigKey Ω k) := x.pos none=0 ∧ x.face none=true
open Classical in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def sheet {K : Type} [CommMonoidWithZero K] (f : (Small Ω) → K) (x : BigKey Ω k) :=
  if frontier x then ∏ i, f (panel x i) else 0
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem sheet_at {K : Type} [CommMonoidWithZero K] (f : (Small Ω) → K) {x : BigKey Ω k}
    (h : frontier x) : sheet f x = ∏ i, f (panel x i) := by
  rw [sheet,ite_eq_left h]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem sheet_off {K : Type} [CommMonoidWithZero K] (f : (Small Ω) → K) {x : BigKey Ω k}
    (h : ¬frontier x) : sheet f x = 0 := by rw [sheet,ite_eq_right h]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
abbrev wide (Ω : Spec) (k : ℕ) := allowable (@torus Ω k)
variable {x y : BigKey Ω k} {a : Term Ω k → ℕ} {hp : 0 < p}
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem hits_sheet (e : 0≤x.pos none)
    (s : (jump (wide Ω k) amp hp a).hit x y) (b : frontier y) :
    frontier x ∧ move amp a none=0 := by
  have h := s.2 none
  rw [b.1,mul_zero] at h
  exact ⟨⟨by omega,(congrFun s.1 none).trans b.2⟩,by omega⟩
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem hits_inside {a : Columns Ω k ℕ}
    (s : (jump (wide Ω k) amp hp (merge 0 a)).hit x y) (i : Fin (k+1)) :
    (jump (flat Ω) Ω.home hp (a i)).hit (panel x i) (panel y i) := by
  refine ⟨funext fun v => congrFun s.1 (inside i v),fun v => ?_⟩
  have h := s.2 (inside i v)
  rw [inside_move] at h
  exact h
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem hits_bind {a : Columns Ω k ℕ} (b : frontier x)
    {g : Fin (k+1) → (Small Ω)} (s : ∀ i, (jump (flat Ω) Ω.home hp (a i)).hit (panel x i) (g i)) :
    (jump (wide Ω k) amp hp (merge 0 a)).hit x (bind true 0 g) := by
  constructor
  · funext v
    rcases v with _|⟨i,v⟩
    · exact b.2
    exact congrFun (s i).1 v
  rintro (_|⟨i,v⟩)
  · rw [none_move,b.1]
    change (0:ℤ)+↑(0:ℕ)=↑p*(0:ℤ)
    simp
  change x.pos (inside i v)+↑(move amp (merge 0 a) (inside i v))=(p:ℤ)*(g i).pos v
  rw [inside_move]
  exact (s i).2 v
end
end
section
noncomputable section
variable {Ω : Spec}
variable {p k d : ℕ}
variable [hp : Fact p.Prime] [Mesh p] (h : Valid Ω p) (D : Scale p)
    (f : Box ℂ_[p] (Small Ω))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem sheet_size (x : BigKey Ω k) :
    ‖sheet (((plain h).space D).get f) x‖ ≤ ‖((machine k h).space D).val x‖*‖f‖^(k+1) := by
  by_cases e : frontier x
  · rw [sheet_at _ e,norm_prod]
    apply (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i (_ : i ∈ (univ : Finset (Fin (k+1)))) =>
      ((plain h).space D).size f (panel x i))).trans
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simp only [ChartFine.norm_space,prod_pow_eq_pow_sum]
    apply pow_le_pow_right₀ (base_largeFine D).le
    apply le_trans _ (Nat.le_add_right _ (correction x))
    change (∑ i, degree (fun _ => 1) (panel x i) + 0) ≤ degree gain x
    simpa only [add_zero] using panel_weight x
  rw [sheet_off _ e,norm_zero]
  positivity
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def embed (k : ℕ) := ((machine k h).space D).build
  (sheet (((plain h).space D).get f)) (sheet_size h D f)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem embed_get (k : ℕ) :
    ((machine k h).space D).get (embed h D f k) = sheet (((plain h).space D).get f) :=
  Weight.build_get _ _ _
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem sheet_smul {K : Type} [NormedField K] (g : (Small Ω) → K) (c : K) (x : BigKey Ω k) :
    sheet (fun i => c*g i) x=c^(k+1)*sheet g x := by
  by_cases e : frontier x
  · rw [sheet_at _ e,sheet_at _ e,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [sheet_off _ e,sheet_off _ e,mul_zero]
end
end
section
noncomputable section
variable {Ω : Spec}
variable {p k d : ℕ}
variable {K : Type} [NontriviallyNormedField K] (hp : 0 < p)
    (f : (Small Ω) → K) {x : BigKey Ω k}
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem sheet_else (e : 0≤x.pos none) (u : ¬frontier x) (a : Term Ω k → ℕ) :
    pick (wide Ω k) amp hp a (sheet f) x=0 := by
  apply Slot.zero_if
  exact fun _ s => sheet_off f fun b => u (hits_sheet e s b).1
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem sheet_extra (e : 0≤x.pos none) (a : Term Ω k → ℕ)
    (u : ∃ j : Extra Ω k, a (.inr j) ≠ 0) :
    pick (wide Ω k) amp hp a (sheet f) x=0 := by
  apply Slot.zero_if
  exact fun _ s => sheet_off f fun b => (extra_move a u).ne' (hits_sheet e s b).2
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem sheet_pick (b : frontier x) (a : Columns Ω k ℕ) :
    pick (wide Ω k) amp hp (merge 0 a) (sheet f) x=
      ∏ i, pick (flat Ω) Ω.home hp (a i) f (panel x i) := by
  classical
  by_cases e : ∀ i, ∃ y, (jump (flat Ω) Ω.home hp (a i)).hit (panel x i) y
  · choose g s using e
    rw [pick,Slot.get _ (hits_bind b s),sheet_at _ (show frontier (bind true 0 g) from ⟨rfl,rfl⟩)]
    apply prod_congr rfl
    intro i _
    rw [panel_bind,pick,Slot.get _ (s i)]
  push Not at e
  obtain ⟨i,c⟩ := e
  have n : ¬∃ y, (jump (wide Ω k) amp hp (merge 0 a)).hit x y :=
    fun ⟨_,s⟩ => c _ (hits_inside s i)
  rw [pick,Slot.off _ n]
  symm
  exact prod_eq_zero (mem_univ i) (Slot.off _ (not_exists.mpr c) _)
end
end
section
noncomputable section
variable {Ω : Spec}
variable {p k d : ℕ}
open Classical
variable [hp : Fact p.Prime] [Mesh p] (D : Scale p) (f : (Small Ω) → ℂ_[p]) {x : BigKey Ω k}
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem cut_front (hd : 0 < d) (b : frontier x) :
    rawCut (ν:=amp) D d (sheet f) x =
      ∏ i, rawCut (ν:=Ω.home) D d f (panel x i) := by
  let o : Fin d := ⟨0,hd⟩
  unfold rawCut
  rw [merge_sum o,Fintype.prod_sum]
  · apply sum_congr rfl
    intro a _
    rw [expand_merge o rfl,piece_merge,sheet_pick _ _ b,prod_mul_distrib]
  intro a h
  obtain ⟨j,hj⟩ := h
  have t : ∃ l : Extra Ω k, expand a (.inr l) ≠ 0 :=
    ⟨j,fun e => hj (Fin.ext e)⟩
  rw [sheet_extra _ _ b.1.ge _ t,mul_zero]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem cut_match (hd : 0 < d) (b : 0 ≤ x.pos none) :
    rawCut (ν:=amp) D d (sheet f) x =
      sheet (rawCut (ν:=Ω.home) D d f) x := by
  by_cases e : frontier x
  · rw [sheet_at _ e,cut_front _ _ hd e]
  rw [sheet_off _ e,rawCut]
  exact sum_eq_zero fun a _ => by rw [sheet_else _ _ b e,mul_zero]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem sheet_cont {g : ℕ → (Small Ω) → ℂ_[p]} (e : ∀ y, Tendsto (g · y) atTop (𝓝 (f y))) :
    Tendsto (fun d => sheet (g d) x) atTop (𝓝 (sheet f x)) := by
  by_cases b : frontier x
  · simp only [sheet_at _ b]
    exact tendsto_finsetProd _ fun i _ => e _
  simp only [sheet_off _ b]
  exact tendsto_const_nhds
end
end
section
noncomputable section
variable {Ω : Spec}
variable {p k d : ℕ}
variable [hp : Fact p.Prime] [Mesh p] (h : Valid Ω p) (D : Scale p)
    (f : Box ℂ_[p] (Small Ω))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem total_match (x : BigKey Ω k) (e : 0 ≤ x.pos none) :
    ((machine k h).space D).get (((machine k h).packet D).total (embed h D f k)) x =
      sheet (((plain h).space D).get (((plain h).packet D).total f)) x := by
  classical
  have y := raw_limitFine (machine k h) D (embed h D f k) x
  rw [embed_get] at y
  exact tendsto_nhds_unique y
    ((sheet_cont ((plain h).space D |>.get (((plain h).packet D).total f))
      (g:=fun d => rawCut (ν:=Ω.home) D d (((plain h).space D).get f))
      (x:=x) (raw_limitFine (plain h) D f)).congr'
        ((eventually_gt_atTop 0).mono fun _ hd => (cut_match D _ hd e).symm))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem frob_getFine {V J : Type} [Fintype J] [Fintype V]
    {E : Region V} {ν : J → V → ℕ} (C : ChartFine p E ν) (u : Box ℂ_[p] (Key E)) (i : Key E) :
    (C.space D).get (C.frob D u) i=toll ℂ_[p] p i.face *
      (C.space D).get ((C.packet D).total u) i := by
  rw [ChartFine.frob,mul_apply_eq_comp,adjusted.read _ (fun _ => rfl)]
  rfl
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem frob_match (x : BigKey Ω k) (e : 0 ≤ x.pos none) :
    ((machine k h).space D).get ((machine k h).frob D (embed h D f k)) x =
      sheet (((plain h).space D).get ((plain h).frob D f)) x := by
  rw [frob_getFine,total_match _ _ _ _ e]
  by_cases b : frontier x
  · rw [sheet_at _ b,sheet_at _ b,panel_toll x b.2,← prod_mul_distrib]
    exact prod_congr rfl (fun i _ => (frob_getFine _ _ _ _).symm)
  rw [sheet_off _ b,sheet_off _ b,mul_zero]
end
end
section
noncomputable section
variable {Ω : Spec}
variable {p k d : ℕ}
variable [hp : Fact p.Prime] [Mesh p] (h : Valid Ω p) (D : Scale p)
    (f : Box ℂ_[p] (Small Ω))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem depth_zero (x : BigKey Ω k) : depth x ≤ 0 ↔ 0 ≤ x.pos none := by
  unfold depth
  omega
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem hidden_sub {K I : Type} [NontriviallyNormedField K]
    {x y : Box K I} (U : Weight K I) {w : I → ℕ}
    (e : ∀ i, w i ≤ 0 → U.get x i=U.get y i) : Hidden w (x-y) 0 := by
  intro i a
  change x i-y i=0
  exact sub_eq_zero.mpr (mul_left_cancel₀ (U.nz i) (e _ a))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem tensor_mod {z : ℂ_[p]} (e : (plain h).frob D f=z • f) (k : ℕ) :
    Hidden depth ((machine k h).frob D (embed h D f k)-z^(k+1) • (embed h D f k)) 0 := by
  apply hidden_sub ((machine k h).space D)
  intro i a
  rw [frob_match _ _ _ _ ((depth_zero i).mp a),e,
    Weight.get_smul,embed_get]
  have b : ((plain h).space D).get (z • f) =
      fun j => z*((plain h).space D).get f j := funext fun j => Weight.get_smul _ _ _ _
  rw [b,sheet_smul]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem sheet_nonzero (u : f≠0) (k : ℕ) :
    ∃ x : BigKey Ω k, 0 ≤ x.pos none ∧ sheet (((plain h).space D).get f) x ≠ 0 := by
  have g := mt ((plain h).space D).vanishes.mp u
  obtain ⟨i,b⟩ := Function.ne_iff.mp g
  let x := bind (k:=k) true 0 (fun _ => i)
  refine ⟨x,le_refl 0,?_⟩
  rw [sheet_at _ (show frontier x from ⟨rfl,rfl⟩)]
  apply prod_ne_zero_iff.mpr
  intro j _
  unfold x
  rw [panel_bind]
  exact b
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem tensor_lift {z : ℂ_[p]} (hz : z ≠ 0)
    (e : (plain h).frob D f=z • f) (u : f≠0) (k : ℕ) :
    ∃ y : Box ℂ_[p] (BigKey Ω k), y ≠ 0 ∧ (machine k h).frob D y = z^(k+1) • y ∧
      ∀ x : BigKey Ω k, 0 ≤ x.pos none →
        ((machine k h).space D).get y x=sheet (((plain h).space D).get f) x := by
  obtain ⟨v,a,c⟩ := elevate h D (pow_ne_zero _ hz) (tensor_mod h D f e k)
  have m (x : BigKey Ω k) (b : 0≤x.pos none) :
      ((machine k h).space D).get (embed h D f k + v) x=sheet (((plain h).space D).get f) x := by
    rw [Weight.get_add,embed_get,Weight.get,a x ((depth_zero _).mpr b),mul_zero,add_zero]
  refine ⟨_,?_,c,m⟩
  intro n
  obtain ⟨x,t,q⟩ := sheet_nonzero h D f u k
  exact q (by rw [← m _ t,n,Weight.get_zero])
end
end
section
noncomputable section
variable {Ω : Spec}
variable {p k d : ℕ}
variable {K : Type} [NontriviallyNormedField K] (g : Box K (Tile Ω))
open Classical in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def put (x : (Small Ω)) := if e : Ω.band x.pos then g ⟨x.face,x.pos,x.valid,e⟩ else 0
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def fill : Box K (Small Ω) := pack (put g) (A:=‖g‖) (by
  intro i
  rw [put]
  split
  · exact at_most _ _
  simp)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem fill_yes (x : (Tile Ω)) : fill g (forget x)=g x := by
  change put g (forget x)=_
  rw [put,dite_eq_left (show Ω.band (forget x).pos from x.valid.2)]
  rfl
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem fill_no (x : (Small Ω)) (e : ¬Ω.band x.pos) : fill g x=0 := by
  change put g x=_
  rw [put,dite_eq_right e]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem fill_nz (e : g ≠ 0) : fill g ≠ 0 := by
  intro a
  apply e
  apply box_ext
  intro x
  rw [← fill_yes,a]
  rfl
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem fill_scale (c : K) : fill (c • g)=c • fill g := by
  apply box_ext
  intro x
  change put _ _=c*put _ _
  unfold put
  split
  · rfl
  rw [mul_zero]
end
end
section
noncomputable section
variable {Ω : Spec}
variable {p k d : ℕ}
variable [hp : Fact p.Prime] [Mesh p] (h : Valid Ω p) (D : Scale p) (g : Box ℂ_[p] (Tile Ω))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem read_yes (x : (Tile Ω)) : ((plain h).space D).get (fill g) (forget x) =
    ((curveChart h).space D).get g x := by
  rw [Weight.get,fill_yes]
  rfl
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem read_no (x : (Small Ω)) (e : ¬Ω.band x.pos) :
    ((plain h).space D).get (fill g) x=0 := by
  rw [Weight.get,fill_no _ _ e,mul_zero]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem pick_yes (a : Ω.Seed → ℕ) (x : (Tile Ω)) :
    pick (flat Ω) Ω.home hp.out.pos a (((plain h).space D).get (fill g)) (forget x) =
      pick (core Ω) Ω.home hp.out.pos a (((curveChart h).space D).get g) x := by
  rw [pick,pick]
  by_cases e : ∃ y, (jump (core Ω) Ω.home hp.out.pos a).hit x y
  · obtain ⟨y,b⟩ := e
    have t : (jump (flat Ω) Ω.home hp.out.pos a).hit (forget x) (forget y) := b
    rw [Slot.get _ t,Slot.get _ b,read_yes]
  rw [Slot.off _ e]
  apply Slot.zero_if
  intro y b
  exact read_no _ _ _ y fun s => e ⟨⟨_,_,y.valid,s⟩,b⟩
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem pick_no (a : Ω.Seed → ℕ) (x : (Small Ω)) (e : ¬Ω.band x.pos) :
    pick (flat Ω) Ω.home hp.out.pos a (((plain h).space D).get (fill g)) x=0 := by
  apply Slot.zero_if
  intro y b
  exact read_no _ _ _ y fun s => e ((Ω.close p hp.out h.char b.2).mpr s)
end
end
section
noncomputable section
variable {Ω : Spec}
variable {p k d : ℕ}
variable [hp : Fact p.Prime] [Mesh p] (h : Valid Ω p) (D : Scale p) (g : Box ℂ_[p] (Tile Ω))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem total_yes (x : (Tile Ω)) :
    ((plain h).space D).get (((plain h).packet D).total (fill g)) (forget x) =
      ((curveChart h).space D).get (((curveChart h).packet D).total g) x := by
  have b := has_readFine (plain h) D (fill g) (forget x)
  simp only [pick_yes] at b
  exact b.unique (has_readFine (curveChart h) D g x)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem total_no (x : (Small Ω)) (e : ¬Ω.band x.pos) :
    ((plain h).space D).get (((plain h).packet D).total (fill g)) x = 0 := by
  have b := has_readFine (plain h) D (fill g) x
  simp only [pick_no _ _ _ _ _ e,mul_zero] at b
  exact b.unique hasSum_zero
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem frob_fill :
    (plain h).frob D (fill g) = fill ((curveChart h).frob D g) := by
  apply ((plain h).space D).ext
  intro x
  by_cases e : Ω.band x.pos
  · let i : (Tile Ω) := ⟨x.face,x.pos,x.valid,e⟩
    change ((plain h).space D).get _ (forget i) = ((plain h).space D).get _ (forget i)
    rw [read_yes,frob_getFine,frob_getFine,total_yes]
    rfl
  rw [read_no _ _ _ _ e,frob_getFine,total_no _ _ _ _ e,mul_zero]
end
end
section
noncomputable section
variable {Ω : Spec}
variable {p : ℕ}
variable [Fact p.Prime] [Mesh p] (h : Valid Ω p) (D : Scale p)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem curve_link (i : Ω.Axis) :
    Commute (diffFine (curveChart h) D i) ((curveChart h).frob D) :=
  diff_linkFine _ _ _ core_ready
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem wide_link (k : ℕ) (i : Big Ω k) :
    Commute (diffFine (machine k h) D i) ((machine k h).frob D) :=
  diff_linkFine _ _ _ (affine_ready _ _)
end
end
section
noncomputable section
variable {Ω : Spec}
variable {p k : ℕ} {K : Type} [NontriviallyNormedField K]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def extract {A : Type} (i : Fin (k+1)) (u : Big Ω k → A) (v : Ω.Axis) := u (inside i v)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def factor (x : (Small Ω) → K) (f : Big Ω k → Bool) (u : Big Ω k → ℤ) (i : Fin (k+1)) :=
  read x (extract i f) (extract i u)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem read_invalid {V : Type} {E : Region V} (x : Key E → K) {f : V → Bool}
    {u : V → ℤ} (e : ¬E f u) : read x f u=0 := by
  rw [R47.read,dite_eq_right e]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem existence (f : Big Ω k → Bool) (u : Big Ω k → ℤ) :
    wide Ω k f u ↔ ∀ i, (flat Ω) (extract i f) (extract i u) := by
  constructor
  · intro b i v
    exact b (inside i v)
  rintro e (_ | ⟨i,v⟩)
  · exact Or.inl rfl
  exact e i v
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem sheet_outside (x : (Small Ω) → K) (f : Big Ω k → Bool) (u : Big Ω k → ℤ) :
    read (sheet x) f u=
      if u none=0 ∧ f none=true then ∏ i, factor x f u i else 0 := by
  by_cases e : wide Ω k f u
  · rw [read_valid _ e]
    let w : BigKey Ω k := ⟨f,u,e⟩
    split
    next h =>
      rw [sheet_at _ (show frontier w from h)]
      exact prod_congr rfl fun i _ => (read_valid x ((existence f u).mp e i)).symm
    next h => exact sheet_off x h
  rw [read_invalid _ e]
  split
  · obtain ⟨i,b⟩ := not_forall.mp (mt (existence f u).mpr e)
    exact (prod_eq_zero (mem_univ i) (read_invalid x b)).symm
  rfl
end
end
section
noncomputable section
variable {Ω : Spec}
variable {p k : ℕ} {K : Type} [NontriviallyNormedField K]
variable (x : (Small Ω) → K) (f : Big Ω k → Bool) (u : Big Ω k → ℤ) (t : Fin (k+1))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def other :=
  if u none=0 ∧ f none=true then ∏ i ∈ univ.erase t, factor x f u i else 0
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem read_isolate :
    read (sheet x) f u = read x (extract t f) (extract t u)*other x f u t := by
  rw [sheet_outside,other]
  split
  · exact (mul_prod_erase _ _ (mem_univ t)).symm
  rw [mul_zero]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem extract_one (j : Ω.Seed) :
    extract t (shove u (amp (.inl (t,j)))) = shove (extract t u) (Ω.home j) := by
  funext v
  simp only [extract,shove,inside_eq,ite_true]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem extract_else {l : Fin (k+1)} (e : l ≠ t) (j : Ω.Seed) :
    extract l (shove u (amp (.inl (t,j)))) = extract l u := by
  funext v
  simp only [extract,shove,inside_eq,Ne.symm e,ite_false,Nat.cast_zero,add_zero]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem other_stays (j : Ω.Seed) :
    other x f (shove u (amp (.inl (t,j)))) t = other x f u t := by
  rw [other,other]
  have h : shove u (amp (.inl (t,j))) none=u none := by
    rw [shove,free_none,Nat.cast_zero,add_zero]
  rw [h]
  split
  · apply prod_congr rfl
    intro l hl
    rw [factor,factor,extract_else u t (mem_erase.mp hl).1 j]
  rfl
end
end
section
noncomputable section
variable {Ω : Spec}
variable {p k : ℕ} {K : Type} [NontriviallyNormedField K]
variable (x : (Small Ω) → K) (f : Big Ω k → Bool) (u : Big Ω k → ℤ)
    (c : K) (i : Big Ω k)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem absent (e : 0≤u none) (a : Term Ω k) (g : 0<amp a none) :
    leg amp i c a (read (sheet x) f) u = 0 := by
  have b : ¬ (shove u (amp a) none=0 ∧ f none=true) := by
    rw [shove]
    omega
  rw [leg,sheet_outside,ite_eq_right b,mul_zero]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem sheet_direct (e : 0≤u none) :
    direct amp i c (read (sheet x) f) u =
      (u i:K)*read (sheet x) f u+
      ∑ t : Fin (k+1), ∑ j : Ω.Seed, leg amp i c (.inl (t,j)) (read (sheet x) f) u := by
  rw [direct,Fintype.sum_sum_type,Fintype.sum_prod_type]
  have h (a : Extra Ω k) : leg amp i c (.inr a) (read (sheet x) f) u = 0 :=
    absent x f u c i e _ (extra_pos _)
  rw [sum_eq_zero (fun a _ => h a),add_zero]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem none_direct (e : 0≤u none) : direct amp none c (read (sheet x) f) u=0 := by
  rw [sheet_direct _ _ _ _ _ e,sheet_outside]
  have h (a : Fin (k+1) × Ω.Seed) : leg amp none c (.inl a) (read (sheet x) f) u = 0 := by
    rw [leg,free_none,Nat.cast_zero,mul_zero,zero_mul]
  simp only [h,sum_const_zero,add_zero]
  split
  next b => rw [b.1,Int.cast_zero,zero_mul]
  rw [mul_zero]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem part_direct (e : 0≤u none) (t : Fin (k+1)) (v : Ω.Axis) :
    direct amp (inside t v) c (read (sheet x) f) u =
      (u (inside t v):K)*read (sheet x) f u+
      ∑ j : Ω.Seed, leg amp (inside t v) c (.inl (t,j)) (read (sheet x) f) u := by
  rw [sheet_direct _ _ _ _ _ e,sum_eq_single t]
  · intro l _ b
    apply sum_eq_zero
    intro j _
    rw [leg,inside_eq,ite_eq_right b,Nat.cast_zero,mul_zero,zero_mul]
  simp
end
end
section
noncomputable section
variable {Ω : Spec}
variable {p k : ℕ}
variable [hp : Fact p.Prime] [Mesh p] (h : Valid Ω p) (D : Scale p) (g : Box ℂ_[p] (Tile Ω))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem read_fill (f : Ω.Axis → Bool) (u : Ω.Axis → ℤ) :
    read (((plain h).space D).get (fill g)) f u =
    read (((curveChart h).space D).get g) f u := by
  by_cases e : (core Ω) f u
  · rw [read_valid _ e,read_valid _ e.1]
    exact read_yes h D g ⟨f,u,e⟩
  simp only [R47.read,dite_eq_right e]
  split
  next a => exact read_no _ _ _ _ (fun t => e ⟨a,t⟩)
  rfl
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem read_bad (f : Ω.Axis → Bool) {u : Ω.Axis → ℤ} (e : ¬Ω.band u) :
    read (((curveChart h).space D).get g) f u=0 := by
  rw [R47.read,dite_eq_right (show ¬(core Ω) f u from fun t => e t.2)]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem fill_cycle (c : CycleFine (curveChart h) D g) : CycleFine (plain h) D (fill g) := by
  constructor
  · intro v i t
    by_cases a : Ω.band v.pos
    · let w : (Tile Ω) := ⟨v.face,v.pos,v.valid,a⟩
      exact (fill_yes g w).trans (c.1 w i t)
    exact fill_no _ _ a
  intro i
  rw [diff_nullFine]
  intro v t
  have l : read (((plain h).space D).get (fill g)) (raised i v) =
      read (((curveChart h).space D).get g) (raised i v) := funext (read_fill h D g _)
  rw [l]
  by_cases a : Ω.band v.pos
  · exact (diff_nullFine _ _ _).mp (c.2 i) ⟨v.face,v.pos,v.valid,a⟩ t
  rw [direct,read_bad _ _ _ _ a,mul_zero,zero_add]
  apply sum_eq_zero
  intro j _
  rw [leg,read_bad _ _ _ _ (mt (Ω.stable v.pos j).mpr a),mul_zero]
end
end
section
noncomputable section
variable {Ω : Spec}
variable {p k : ℕ} {K : Type} [NontriviallyNormedField K]
variable (x : (Small Ω) → K) (f : Big Ω k → Bool) (u : Big Ω k → ℤ) (t : Fin (k+1))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem part_isolate (c : K) (v : Ω.Axis) (e : 0≤u none) :
    direct amp (inside t v) c (read (sheet x) f) u =
      direct Ω.home v c (read x (extract t f)) (extract t u) * other x f u t := by
  rw [part_direct _ _ _ _ e,read_isolate x f u t,direct,add_mul,Finset.sum_mul]
  congr 1
  · rw [mul_assoc]
    rfl
  apply sum_congr rfl
  intro j _
  rw [leg,leg,inside_eq,ite_eq_left rfl,read_isolate _ _ _ t,extract_one,other_stays]
  simp only [mul_assoc]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem extract_set (v : Ω.Axis) :
    extract t (setAt (inside t v) true f)=setAt v true (extract t f) := by
  funext w
  by_cases h : w=v
  · simp only [extract,h,set_self]
  have b : inside t w ≠ inside t v := by simp [inside,h]
  rw [set_else h,extract,set_else b]
  rfl
variable [hp : Fact p.Prime] [Mesh p] (h : Valid Ω p) (D : Scale p)
    (g : Box ℂ_[p] (Small Ω))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem sheet_cycle (a : CycleFine (plain h) D g) (i : Big Ω k) (v : BigKey Ω k)
    (e : 0≤v.pos none) (b : v.face i=false) :
    direct amp i D.pi (read (sheet (((plain h).space D).get g)) (raised i v)) v.pos = 0 := by
  rcases i with _ | ⟨l,w⟩
  · exact none_direct _ _ _ _ e
  change direct amp (inside l w) _ (read (sheet _) (raised (inside l w) v)) _ = 0
  rw [part_isolate _ _ _ l _ _ e,raised,extract_set]
  have t := (diff_nullFine _ _ _).mp (a.2 w) (panel v l) b
  exact (congrArg (· * _) t).trans (zero_mul _)
end
end
section
noncomputable section
variable {Ω : Spec}
variable {p k : ℕ}
variable [hp : Fact p.Prime] [Mesh p] (h : Valid Ω p) (D : Scale p)
    (g : Box ℂ_[p] (Small Ω)) (y : Box ℂ_[p] (BigKey Ω k))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def Covers :=
  ∀ v : BigKey Ω k, 0≤v.pos none →
    ((machine k h).space D).get y v=sheet (((plain h).space D).get g) v
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem cover_read (a : Covers h D g y) (f : Big Ω k → Bool) (u : Big Ω k → ℤ)
    (e : 0 ≤ u none) :
    read (((machine k h).space D).get y) f u =
      read (sheet (((plain h).space D).get g)) f u := by
  by_cases b : wide Ω k f u
  · rw [read_valid _ b,read_valid _ b]
    exact a ⟨f,u,b⟩ e
  rw [read_invalid _ b,read_invalid _ b]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem cover_high (a : Covers h D g y) (u : High g) (v : BigKey Ω k)
    (e : 0≤v.pos none) (i : Big Ω k) (b : v.face i=false) : y v=0 := by
  apply mul_left_cancel₀ (((machine k h).space D).nz v)
  rw [mul_zero]
  change ((machine k h).space D).get y v=0
  rw [a v e]
  by_cases t : frontier v
  · rw [sheet_at _ t]
    rcases i with _|⟨l,w⟩
    · exact False.elim ((Bool.false_ne_true) (b.symm.trans t.2))
    exact prod_eq_zero (mem_univ l) (high_getFine _ _ w u (panel v l) b)
  exact sheet_off _ t
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem top_all (a : Covers h D g y) (u : High g)
    {z : ℂ_[p]} (hz : z≠0) (e : (machine k h).frob D y=z • y) : High y := by
  intro v i b
  let f := fun m : Big Ω k → Bool => m i=false
  let S := sectionOp ℂ_[p] (wide Ω k) f
  have s : Hidden depth (S y) 0 := by
    intro w t
    rw [show S=sectionOp ℂ_[p] (wide Ω k) f from rfl,section_get]
    split
    next c => exact cover_high _ _ _ _ a u w ((depth_zero _).mp t) i c
    rfl
  have q : (machine k h).frob D (S y) = z • S y := by
    rw [← mul_apply_eq_comp,← (section_frobFine (machine k h) D f).eq,mul_apply_eq_comp,e,map_smul]
  have m := (big_pushes h D k).kill s hz q
  have r : S y v=0 := by rw [m];rfl
  rwa [show S=sectionOp ℂ_[p] (wide Ω k) f from rfl,section_get,ite_eq_left (show f _ from b)] at r
end
end
section
noncomputable section
variable {Ω : Spec}
variable {p k : ℕ}
variable [hp : Fact p.Prime] [Mesh p] (h : Valid Ω p) (D : Scale p)
    (g : Box ℂ_[p] (Small Ω)) (y : Box ℂ_[p] (BigKey Ω k))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem cover_direct (a : Covers h D g y) (i : Big Ω k) (v : BigKey Ω k)
    (e : 0≤v.pos none) :
    direct amp i D.pi (read (((machine k h).space D).get y) (raised i v)) v.pos =
    direct amp i D.pi (read (sheet (((plain h).space D).get g)) (raised i v)) v.pos := by
  rw [direct,direct,cover_read h D g y a _ _ e]
  congr 1
  apply sum_congr rfl
  intro l _
  rw [leg,leg,cover_read h D g y a _ _ (by rw [shove];omega)]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem cover_cycle (a : Covers h D g y) (u : CycleFine (plain h) D g)
    {z : ℂ_[p]} (hz : z≠0) (e : (machine k h).frob D y=z • y) :
    CycleFine (machine k h) D y := by
  refine ⟨top_all h D g y a u.1 hz e,fun i => ?_⟩
  apply (big_pushes h D k).kill _ hz
  · rw [← mul_apply_eq_comp,← (wide_link h D k i).eq,mul_apply_eq_comp,e,map_smul]
  intro v t
  have m := (depth_zero v).mp t
  apply mul_left_cancel₀ (((machine k h).space D).nz v)
  rw [mul_zero]
  change ((machine k h).space D).get _ v=0
  rw [diff_getFine,cover_direct h D g y a _ _ m]
  cases b : v.face i
  · exact sheet_cycle h D g u i v m b
  rfl
end
end
end GLPrime.DW
end
-- Dwork.Spikes
section
namespace GLPrime.DW
open R44 R40.PAdic Finset Filter Topology
open R45 hiding Axis Seed home Blocks Big Term inside torus gain tie amp home_cost amp_cost machine BigKey depth depth_step falls big_pushes elevate
open R46 (pick rule_oneFine has_readFine rawCut raw_limitFine)
open R47 hiding band_shove core_ready curve_link wide_link
open R48 (High CycleFine high_getFine diff_nullFine direct_zero)
open R49 (Fits Principal Minor wall wall_iff wall_closed read_witness diff_witnessFine)
open R50 (Root focus spot_preserves spot_range Marked Stay stay_iff marked_iff stay_proj)
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def chief : Big Ω k → Term Ω k
  | some t => .inr (.inl t)
  | none => .inr (.inr (.inr ()))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def spike (i : Big Ω k) := amp (chief i)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem spike_none (i : Big Ω k) :
    spike i none = if i=none then Ω.T.K else mult Ω.T.p := by
  cases i <;> simp [spike,chief,amp,atom]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem spike_inner (i : Big Ω k) (t : Blocks Ω k) :
    spike i (some t) = if i=some t then Ω.T.S else 0 := by
  cases i <;> simp [spike,chief,amp,atom,eq_comm]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem spike_self (i : Big Ω k) :
    spike i i = if i=none then Ω.T.K else Ω.T.S := by
  cases i
  · exact spike_none _
  simp [spike_inner]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem spike_pos (i : Big Ω k) : 0 < spike i i := by
  rw [spike_self]
  split
  · exact Ω.T.Kpos
  exact Ω.T.Spos
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem spike_reg (i : Big Ω k) : ¬ Ω.T.p ∣ spike i i := by
  rw [spike_self]
  split
  · exact Ω.T.Kunit
  exact Ω.T.Sunit
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem spike_plus (i : Big Ω k) : ∃ d, spike i i = d+1 ∧ mult Ω.T.p ∣ d := by
  rw [spike_self]
  split
  · exact Ω.T.Kstep
  exact Ω.T.Sstep
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem spike_rest {i v : Big Ω k} (e : v ≠ i) : mult Ω.T.p ∣ spike i v := by
  cases v with
  | none => rw [spike_none,ite_eq_right (Ne.symm e)]
  | some v => rw [spike_inner,ite_eq_right (Ne.symm e)];exact dvd_zero _
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def smallLoad : Big Ω k → ℕ
  | some _ => 3
  | none => inner Ω.T.p + 1
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem lower_term (d : Divisible Ω) {i : Big Ω k} {j : Term Ω k} (e : j≠chief i)
    (b : amp j i ≠ 0) :
    load gain (amp j) ≤ smallLoad i * Ω.T.L ∧ mult Ω.T.p ∣ amp j i ∧
      ∃ t, ∀ l, l ≠ t → mult Ω.T.p ∣ amp j l := by
  have h := inner_le Ω.T.p
  have u := Ω.T.tinyU
  have v := Ω.T.tinyV
  have g : 3*Ω.T.L ≤ smallLoad i * Ω.T.L := by
    apply Nat.mul_le_mul_right
    cases i <;> simp [smallLoad] <;> omega
  rcases j with ⟨l,f⟩|(t|(⟨a,w⟩|_))
  · have r (x : Big Ω k) : mult Ω.T.p ∣ amp (.inl (l,f)) x := by
      rcases x with _|⟨i,y⟩
      · rw [free_none];exact dvd_zero _
      change mult Ω.T.p ∣ amp (.inl (l,f)) (inside i y)
      rw [inside_eq]
      split
      · exact d _ _
      exact dvd_zero _
    refine ⟨?_,r _,i,fun l _ => r l⟩
    rw [amp,spread_load]
    exact (Ω.cost _).trans (by omega)
  · cases i with
    | none =>
      refine ⟨?_,by simp [amp,atom],some t,?_⟩
      · simp [amp,load_add,load_atom,gain,Ω.T.ruleS,smallLoad,add_mul]
        omega
      intro l ne
      rcases l with _|x
      · simp [amp,atom]
      simp [amp,atom,ne,Ne.symm ne]
    | some s =>
      have m : s≠t := by rintro rfl;exact e rfl
      simp [amp,atom,m] at b
  · have r (x : Big Ω k) : mult Ω.T.p ∣ tie a w x := by
      simp only [tie,Pi.add_apply,atom]
      apply dvd_add
      · apply dvd_add <;> split <;> simp
      split <;> simp
    refine ⟨?_,r _,i,fun l _ => r l⟩
    simp only [amp,tie,inside,load_add,load_atom,gain]
    omega
  cases i
  · exact (e rfl).elim
  simp [amp,atom] at b
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem b_width {t : Blocks Ω k} {j : Term Ω k} (e : amp j (some t) ≠ 0) :
    amp j none ≤ mult Ω.T.p := by
  rcases j with ⟨l,d⟩|(w|(⟨u,v⟩|_))
  · rw [free_none];exact Nat.zero_le _
  · simp [amp,atom]
  · simp [amp,tie,inside,atom]
  simp [amp,atom] at e
end
end
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable (i : Big Ω k) (x : BigKey Ω k)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def ascend : BigKey Ω k :=
  ⟨raised i x,shove x.pos (spike i),
    (affine_ready torus amp).grow i (chief i) x.valid (spike_pos i).ne'⟩
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def mayDrop := x.face i=true ∧ (spike i i:ℤ) ≤ x.pos i
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem ascending (v : BigKey Ω k) (w : Blocks Ω k) :
    (if v.face (some w) then 1 else 0:ℤ) ≤ v.pos (some w) :=
  (v.valid (some w)).resolve_left (by simp [torus])
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem inner_nonneg (t : Blocks Ω k) : 0 ≤ x.pos (some t) := by
  have a := ascending x t
  split at a <;> omega
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def descend (b : mayDrop i x) : BigKey Ω k where
  face := setAt i false x.face
  pos := fun j => x.pos j-(spike i j:ℤ)
  valid := by
    rintro (_ | t)
    · exact Or.inl rfl
    right
    by_cases e : some t=i
    · subst i
      rw [set_self]
      exact sub_nonneg.mpr b.2
    simp only [set_else e,spike_inner,Ne.symm e,ite_false,Nat.cast_zero,sub_zero]
    exact ascending x t
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem down_front (b : mayDrop i x) : (descend i x b).face i=false := set_self _ _ _
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem asc_desc (b : mayDrop i x) : ascend i (descend i x b)=x := by
  apply Key.ext
  · simp only [ascend,raised,descend,set_twice,set_no b.1]
  funext j
  simp only [ascend,descend,shove,sub_add_cancel]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem desc_asc (e : x.face i=false) (b : mayDrop i (ascend i x)) :
    descend i (ascend i x) b=x := by
  apply Key.ext
  · simp only [ascend,raised,descend,set_twice,set_no e]
  funext j
  simp only [ascend,descend,shove,add_sub_cancel_right]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem can_asc (e : 0 ≤ x.pos i) : mayDrop i (ascend i x) :=
  ⟨set_self _ _ _,le_add_of_nonneg_left e⟩
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem down_nonneg (b : mayDrop i x) : 0 ≤ (descend i x b).pos i := sub_nonneg.mpr b.2
end
end
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable (x : BigKey Ω k)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem inner_grows (s t : Blocks Ω k) :
    ((ascend (some t) x).pos (some s)).natAbs =
      (x.pos (some s)).natAbs + if t=s then Ω.T.S else 0 := by
  have e := inner_nonneg x s
  have g : (ascend (some t) x).pos (some s) =
      x.pos (some s) + (spike (some t) (some s):ℤ) := rfl
  rw [g,spike_inner]
  by_cases b : t=s <;> simp only [b,Option.some.injEq,ite_true,ite_false] <;> omega
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem inner_spent (t : Blocks Ω k) :
    (∑ s, Ω.T.U*((ascend (some t) x).pos (some s)).natAbs) =
      (∑ s, Ω.T.U*(x.pos (some s)).natAbs) + inner Ω.T.p*Ω.T.L := by
  simp only [inner_grows,mul_add,sum_add_distrib,← Finset.mul_sum,
    sum_ite_eq,mem_univ,ite_true,Ω.T.ruleS]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem rise_degree (i : Big Ω k) (e : 0 ≤ x.pos i) :
    degree gain x + targetRate i*Ω.T.L ≤ degree gain (ascend i x) + Ω.T.L := by
  simp only [degree,level,Fintype.sum_option,gain]
  cases i with
  | some t =>
    rw [inner_spent,targetRate]
    have h : (ascend (some t) x).pos none=x.pos none+mult Ω.T.p := by
      change shove x.pos (spike (some t)) none = _
      simp [shove,spike_none]
    rw [h]
    have hv : (x.pos none).natAbs ≤ (x.pos none+mult Ω.T.p).natAbs+mult Ω.T.p := by omega
    have t := Nat.mul_le_mul_left Ω.T.V hv
    rw [mul_add] at t
    have v := Ω.T.tinyV
    omega
  | none =>
    have h : (ascend none x).pos none=x.pos none+Ω.T.K := by
      change shove x.pos (spike none) none = _
      simp [shove,spike_none]
    have b (s) : (ascend none x).pos (some s)=x.pos (some s) := by
      change shove x.pos (spike none) (some s)=_
      simp [shove,spike_inner]
    simp only [b,h,targetRate]
    have hv : (x.pos none + Ω.T.K).natAbs = (x.pos none).natAbs+Ω.T.K := by omega
    rw [hv,mul_add,Ω.T.ruleK]
    omega
end
end
end GLPrime.DW
end
-- Dwork.Charges
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW
open R44 R40.PAdic Finset Filter Topology
open R45 hiding Axis Seed home Blocks Big Term inside torus gain tie amp home_cost amp_cost machine BigKey depth depth_step falls big_pushes elevate
open R47 hiding band_shove core_ready curve_link wide_link
open R48 (High CycleFine high_getFine diff_nullFine direct_zero)
open R49 (Fits Principal Minor wall wall_iff wall_closed read_witness diff_witnessFine)
open R50 (Root focus spot_preserves spot_range Marked Stay stay_iff marked_iff stay_proj)
variable {Ω : Spec} {k p : ℕ}
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def tag (x : BigKey Ω k) (i : Big Ω k) :=
  bias Ω.T.p (targetRate i) (x.face i) (x.pos i)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def totalCost (x : BigKey Ω k) := degree gain x + correction x
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def spill (p : ℕ) := if p ≤ 3 then 80 else 0
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem spill_bound (q a : ℕ) (f : Bool) (x y : ℤ) :
    bias q a f y ≤ bias q a f x + spill q := by
  have h := wave_bound q y
  have h' := wave_bound q (y+1)
  unfold bias spill
  split_ifs <;> omega
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem lower_credit (i : Big Ω k) (j : ℤ) :
    bias Ω.T.p (targetRate i) true j + spill Ω.T.p + smallLoad i + 1 ≤
      bias Ω.T.p (targetRate i) false j + (100 + margin Ω.T.p) := by
  have g := wave_bound Ω.T.p j
  have t := inner_le Ω.T.p
  simp only [bias,ite_true,Bool.false_eq_true,ite_false]
  have s : 3 < Ω.T.p → inner Ω.T.p + 3 ≤ outer Ω.T.p := by
    unfold inner outer
    split_ifs <;> omega
  cases i <;> simp only [targetRate,smallLoad,margin,spill] <;> split_ifs <;> omega
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem totalCost_eq [Mesh p] (h : Valid Ω p) (x : BigKey Ω k) :
    (machine k h).charge x = totalCost x := rfl
variable (i : Big Ω k) (x : BigKey Ω k)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem tag_sum : ∑ j, tag x j = tag x i + ∑ j ∈ univ.erase i, tag x j :=
  (add_sum_erase _ _ (mem_univ _)).symm
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem correction_eq : correction x = (∑ j, tag x j) * Ω.T.L := rfl
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem rise_tag (e : x.face i = false) :
    (∑ j, tag (ascend i x) j) + targetRate i = (∑ j, tag x j) + 101 := by
  have s : (∑ j ∈ univ.erase i, tag (ascend i x) j) = ∑ j ∈ univ.erase i, tag x j := by
    refine sum_congr rfl (fun j hj => ?_)
    have a := (mem_erase.mp hj).1
    simp only [tag,ascend,raised,shove,set_else a,bias_add _ _ _ _ (spike_rest a)]
  rw [tag_sum i,tag_sum i x,s,add_right_comm,add_right_comm _ _ 101]
  congr 1
  simp only [tag,ascend,raised,shove,set_self,e]
  exact bias_shift _ _ _ (spike_plus _)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem rise_cost (e : x.face i = false) (b : 0 ≤ x.pos i) :
    totalCost x + 100*Ω.T.L ≤ totalCost (ascend i x) := by
  have g := rise_degree x i b
  have t := congrArg (· * Ω.T.L) (rise_tag i x e)
  simp only [add_mul] at t
  rw [totalCost,totalCost,correction_eq,correction_eq]
  omega
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem vertical_cost (b : x.face i=false) (y : BigKey Ω k) (f : y.face=raised i x)
    (e : y.pos=x.pos) :
    totalCost y+1 ≤ totalCost x + credit Ω.T.p (x.pos i)*Ω.T.L := by
  have t (j) (h : j ≠ i) : tag y j = tag x j := by simp [tag,f,raised,set_else h,e]
  have r : (∑ j, tag y j) + 1 ≤ (∑ j, tag x j) + credit Ω.T.p (x.pos i) := by
    rw [tag_sum i, tag_sum i x,
      sum_congr rfl (s₁:=univ.erase i) (f:=tag y) (g:=tag x) (fun j hj => t j (mem_erase.mp hj).1), add_right_comm,add_right_comm (tag x i)]
    apply Nat.add_le_add_right
    simp only [tag,f,raised,set_self,b,e]
    apply vertical_credit
    have := inner_le Ω.T.p
    cases i <;> simp [targetRate] <;> omega
  have s := Nat.mul_le_mul_right Ω.T.L r
  simp only [add_mul,one_mul] at s
  have l := Ω.T.Lpos
  simp only [totalCost,degree,e,correction_eq]
  omega
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem rest_cost {y : BigKey Ω k} {w : Big Ω k → ℕ} (f : y.face=raised i x)
    (e : y.pos=shove x.pos w)
    (a : ∃ t, ∀ l, l ≠ t → mult Ω.T.p ∣ w l) :
    ∑ j ∈ univ.erase i, tag y j ≤ (∑ j ∈ univ.erase i, tag x j) + spill Ω.T.p := by
  obtain ⟨t,a⟩ := a
  classical
  calc
    _ ≤ ∑ j ∈ univ.erase i, (tag x j + if j = t then spill Ω.T.p else 0) := by
      apply sum_le_sum
      intro j hj
      have u := (mem_erase.mp hj).1
      simp only [tag,f,raised,e,set_else u,shove]
      split
      · exact spill_bound _ _ _ _ _
      next he => rw [bias_add _ _ _ _ (a j he),add_zero]
    _ ≤ _ := by rw [sum_add_distrib,sum_ite_eq'];split <;> omega
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem minor_cost (d : Divisible Ω) (b : x.face i=false) (j : Term Ω k)
    (nj : j≠chief i) (h : amp j i ≠ 0) (y : BigKey Ω k)
    (f : y.face=raised i x) (e : y.pos=shove x.pos (amp j)) :
    totalCost y + 1 ≤ totalCost x + (100 + margin Ω.T.p)*Ω.T.L := by
  obtain ⟨s,m,a⟩ := lower_term d nj h
  have g := rest_cost i x f e a
  have u : tag y i + spill Ω.T.p + smallLoad i + 1 ≤ tag x i + (100 + margin Ω.T.p) := by
    simp only [tag,f,e,raised,set_self,b,shove,bias_add _ _ true _ m]
    exact lower_credit i _
  have r : (∑ l, tag y l) + smallLoad i + 1 ≤ (∑ l, tag x l) + (100 + margin Ω.T.p) := by
    rw [tag_sum i,tag_sum i x]
    omega
  have v := Nat.mul_le_mul_right Ω.T.L r
  simp only [add_mul,one_mul] at v
  have l := Ω.T.Lpos
  have t := shove_bound gain x.pos (amp j)
  simp only [totalCost,degree,e,correction_eq,add_mul]
  omega
end GLPrime.DW
end
end
-- Dwork.Principal
section
namespace GLPrime.DW
open R44 R40.PAdic Finset Filter Topology
open R45 hiding Axis Seed home Blocks Big Term inside torus gain tie amp home_cost amp_cost machine BigKey depth depth_step falls big_pushes elevate
open R46 (pick rule_oneFine has_readFine rawCut raw_limitFine)
open R47 hiding band_shove core_ready curve_link wide_link
open R48 (High CycleFine high_getFine diff_nullFine direct_zero)
open R49 (Fits Principal Minor wall wall_iff wall_closed read_witness diff_witnessFine)
open R50 (Root focus spot_preserves spot_range Marked Stay stay_iff marked_iff stay_proj)
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable [hp : Fact p.Prime] [Mesh p] (D : Scale p) (h : Valid Ω p)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def amount (i : Big Ω k) := D.pi * (spike i i:ℂ_[p])
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem amount_nz (i : Big Ω k) : amount D i ≠ 0 :=
  mul_ne_zero D.pi_ne (Nat.cast_ne_zero.mpr (spike_pos i).ne')
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def invRate (_D : Scale p) (_i : Big Ω k) : ℝ := 1
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def errRate (_i : Big Ω k) := (baseFine D)⁻¹
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem inv_nonneg (i : Big Ω k) : 0 ≤ invRate D i := zero_le_one
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem inv_le (i : Big Ω k) : invRate D i ≤ 1 := le_rfl
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem err_pos (i : Big Ω k) : 0 < errRate D i := inv_pos.mpr (base_posFine D)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem strict_gap (i : Big Ω k) : invRate D i * errRate D i < 1 := by
  rw [invRate,one_mul]
  exact inv_lt_one_of_one_lt₀ (base_largeFine D)
include h in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem amount_norm (i : Big Ω k) : ‖(amount D i)⁻¹‖=baseFine D^(100*Ω.T.L) := by
  have g := spike_reg i
  rw [← h.char] at g
  rw [amount,norm_inv,norm_mul,cp_pow p (spike_pos i).ne',
    multiplicity_eq_zero_of_not_dvd g,pow_zero,inv_one,mul_one,← h.size,rate_pi,
    Scale.c,norm_inv]
end
end
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable [hp : Fact p.Prime] [Mesh p] (D : Scale p) (h : Valid Ω p)
variable (i : Big Ω k)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def lowerSlot : Slot (BigKey Ω k) (BigKey Ω k) where
  hit v w := ∃ b : mayDrop i v, w=descend i v b
  unique := by
    rintro v w z ⟨b,rfl⟩ ⟨a,rfl⟩
    rfl
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem backwards_bound (v w : BigKey Ω k) (e : (lowerSlot i).hit v w) :
    ‖(amount D i)⁻¹‖*‖((machine k h).space D).val w‖ ≤
      ‖((machine k h).space D).val v‖*invRate D i := by
  obtain ⟨b,rfl⟩ := e
  have l := rise_cost i (descend i v b) (down_front _ _ _) (down_nonneg _ _ _)
  rw [asc_desc] at l
  rw [amount_norm _ h,ChartFine.norm_space,ChartFine.norm_space,totalCost_eq,totalCost_eq,
    invRate,mul_one,mul_comm,← pow_add]
  exact pow_le_pow_right₀ (base_largeFine D).le l
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def back := ((lowerSlot i).realize (a:=fun _ => (amount D i)⁻¹)
    (inv_nonneg D i) (backwards_bound D h i)).choose
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem back_norm (x : Box ℂ_[p] (BigKey Ω k)) :
    ‖back D h i x‖ ≤ invRate D i*‖x‖ :=
  ((back D h i).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (((lowerSlot i).realize (a:=fun _ => (amount D i)⁻¹)
      (inv_nonneg D i) (backwards_bound D h i)).choose_spec.1) (norm_nonneg _))
open Classical in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem back_get (x : Box ℂ_[p] (BigKey Ω k)) (v : BigKey Ω k) :
    ((machine k h).space D).get (back D h i x) v =
      if b : mayDrop i v then (amount D i)⁻¹*((machine k h).space D).get x (descend i v b)
      else 0 := by
  rw [back,((lowerSlot i).realize (a:=fun _ => (amount D i)⁻¹)
    (inv_nonneg D i) (backwards_bound D h i)).choose_spec.2]
  split
  next b => rw [Slot.get _ (show (lowerSlot i).hit v (descend i v b) from ⟨b,rfl⟩)]
  next b => rw [(lowerSlot i).off (i:=v) (fun ⟨_,t,_⟩ => b t),mul_zero]
end
end
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable [hp : Fact p.Prime] [Mesh p] (D : Scale p) (h : Valid Ω p)
variable (i : Big Ω k)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def front :=
  sectionOp ℂ_[p] (wide Ω k) (fun f => f i=false) * toeFine (machine k h) D i (chief i)
variable (x : Box ℂ_[p] (BigKey Ω k))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem front_get (v : BigKey Ω k) :
    ((machine k h).space D).get (front D h i x) v =
      if v.face i then 0 else amount D i*((machine k h).space D).get x (ascend i v) := by
  rw [front,mul_apply_eq_comp,section_read,toe_getFine,leg]
  cases e : v.face i
  · simp only [ite_true,Bool.false_eq_true,ite_false]
    exact congrArg (_*·) (read_valid _ (ascend i v).valid)
  simp
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem paid (v : BigKey Ω k) (f : Big Ω k → Bool) (u : Big Ω k → ℤ)
    (c : ℂ_[p]) (s : ℕ) (hc : ‖c‖ * baseFine D ^ s ≤ 1)
    (l : ∀ y : BigKey Ω k, y.face=f → y.pos=u → totalCost y + 1 ≤ totalCost v + s) :
    ‖c*read (((machine k h).space D).get x) f u‖ ≤
      ‖((machine k h).space D).val v‖*(errRate D i*‖x‖) := by
  have r := base_posFine D
  have q := err_pos D i
  by_cases b : wide Ω k f u
  · let y : BigKey Ω k := ⟨f,u,b⟩
    have t := l y rfl rfl
    rw [read_valid _ b,norm_mul,← mul_assoc]
    apply (mul_le_mul_of_nonneg_left (((machine k h).space D).size x y)
      (norm_nonneg c)).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [ChartFine.norm_space,ChartFine.norm_space,totalCost_eq,totalCost_eq,errRate,
      ← div_eq_mul_inv,le_div_iff₀ r,mul_assoc,← pow_succ]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (base_largeFine D).le t) (norm_nonneg c)).trans
    rw [add_comm (totalCost v),pow_add,← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hc
  rw [read_invalid _ b,mul_zero,norm_zero]
  positivity
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem paid_row (v : BigKey Ω k) (e : v.face i=false) :
    ‖(v.pos i:ℂ_[p])*read (((machine k h).space D).get x) (raised i v) v.pos‖ ≤
      ‖((machine k h).space D).val v‖*(errRate D i*‖x‖) := by
  apply paid D h i x v _ _ _ _ (p_economy D (v.pos i))
  rw [h.size]
  intro y f l
  have a := vertical_cost i v e y f l
  rw [← h.char] at a
  exact a
variable [dv : Fact (Divisible Ω)]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem paid_leg (v : BigKey Ω k) (e : v.face i=false) (j : Term Ω k) (t : j ≠ chief i) :
    ‖leg amp i D.pi j (read (((machine k h).space D).get x) (raised i v)) v.pos‖ ≤
      ‖((machine k h).space D).val v‖*(errRate D i*‖x‖) := by
  rw [leg]
  by_cases u : amp j i = 0
  · rw [u,Nat.cast_zero,mul_zero,zero_mul,norm_zero]
    have := err_pos D i
    positivity
  have m := (lower_term dv.out t u).2.1
  rw [← h.char] at m
  apply paid D h i x v _ _ _ _ (toe_economy D _ m)
  rw [h.size]
  intro y f l
  have a := minor_cost i v dv.out e _ t u y f l
  rw [← h.char] at a
  exact a
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem front_error :
    ‖(diffFine (machine k h) D i - front D h i) x‖ ≤ errRate D i*‖x‖ := by
  classical
  have r := err_pos D i
  apply supremum (by positivity)
  intro v
  apply le_of_mul_le_mul_left _ (((machine k h).space D).positive v)
  rw [← norm_mul]
  change ‖((machine k h).space D).get ((diffFine (machine k h) D i - front D h i) x) v‖ ≤ _
  rw [sub_apply,← Weight.read_apply,map_sub,Weight.read_apply,Weight.read_apply,diff_getFine,front_get]
  cases e : v.face i
  case true =>
    simp only [ite_true,sub_zero,norm_zero]
    positivity
  simp only [Bool.false_eq_true,ite_false,direct]
  let f (j : Term Ω k) := leg amp i D.pi j
    (read (((machine k h).space D).get x) (raised i v)) v.pos
  have s : amount D i*((machine k h).space D).get x (ascend i v) = f (chief i) := by
    simp only [f,leg]
    exact congrArg (_ * ·) (read_valid _ (ascend i v).valid).symm
  rw [s,add_sub_assoc,← sum_erase_eq_sub (f:=f) (mem_univ (chief i))]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  refine max_le (paid_row D h i x v e) ?_
  exact R42.ultra_sum _ _ (by positivity) fun j hj => paid_leg D h i x v e j (mem_erase.mp hj).1
end
end
end GLPrime.DW
end
-- Dwork.Solve
section
namespace GLPrime.DW
open R44 R40.PAdic Finset Filter Topology
open R45 hiding Axis Seed home Blocks Big Term inside torus gain tie amp home_cost amp_cost machine BigKey depth depth_step falls big_pushes elevate
open R46 (pick rule_oneFine has_readFine rawCut raw_limitFine)
open R47 hiding band_shove core_ready curve_link wide_link
open R48 (High CycleFine high_getFine diff_nullFine direct_zero)
open R49 (Fits Principal Minor wall wall_iff wall_closed read_witness diff_witnessFine)
open R50 (Root focus spot_preserves spot_range Marked Stay stay_iff marked_iff stay_proj)
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable [hp : Fact p.Prime] [Mesh p] (D : Scale p) (h : Valid Ω p)
variable (i : Big Ω k)
variable (x : Box ℂ_[p] (BigKey Ω k))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem row_zero {K I : Type} [NontriviallyNormedField K]
    (U : Weight K I) (v : Box K I) (i : I) :
    U.get v i=0 ↔ v i=0 := by rw [Weight.get,mul_eq_zero];simp [U.nz]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem row_same {K I : Type} [NontriviallyNormedField K]
    (U : Weight K I) (v w : Box K I) (i : I) :
    U.get v i=U.get w i ↔ v i=w i := by
  rw [Weight.get,Weight.get,mul_right_inj' (U.nz _)]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem front_back (a : ∀ v, x v≠0 → v.face i=false ∧ 0≤v.pos i) :
    front D h i (back D h i x)=x := by
  apply ((machine k h).space D).ext
  intro v
  rw [front_get]
  by_cases e : v.face i=false ∧ 0≤v.pos i
  · rw [e.1,back_get,dite_eq_left (can_asc i v e.2),desc_asc _ _ e.1,
      mul_inv_cancel_left₀ (amount_nz _ _)]
    rfl
  rw [(row_zero _ _ _).mpr (not_ne_iff.mp (mt (a v) e))]
  split
  · rfl
  next b =>
    have t : ¬mayDrop i (ascend i v) := by
      intro l
      have y : (spike i i:ℤ) ≤ v.pos i+(spike i i:ℤ) := l.2
      exact e ⟨Bool.eq_false_iff.mpr b,by omega⟩
    rw [back_get,dite_eq_right t,mul_zero]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem back_front : ‖x-back D h i (front D h i x)‖ ≤ ‖x‖ := by
  apply supremum (norm_nonneg _)
  intro v
  change ‖x v-back D h i (front D h i x) v‖ ≤ _
  by_cases b : mayDrop i v
  · have t : back D h i (front D h i x) v = x v := by
      rw [← row_same ((machine k h).space D),back_get,dite_eq_left b,front_get,
        down_front,asc_desc,ite_eq_right Bool.false_ne_true,inv_mul_cancel_left₀ (amount_nz _ _)]
    rw [t,sub_self,norm_zero]
    exact norm_nonneg _
  have t : back D h i (front D h i x) v=0 := by
    rw [← row_zero ((machine k h).space D),back_get,dite_eq_right b]
  rw [t,sub_zero]
  exact at_most _ _
end
end
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable {K : Type} [NontriviallyNormedField K]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
abbrev BandFace (Ω : Spec) (k : ℕ) := (Big Ω k → Bool) → Prop
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def strip (B : BandFace Ω k) (P : ℤ → Prop) :=
  wall K (BigKey Ω k) (fun v => B v.face ∧ P (v.pos none))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def below (B : BandFace Ω k) (i : Big Ω k) : BandFace Ω k :=
  fun f => f i=false ∧ B (setAt i true f)
end
end
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable (s t : Blocks Ω k) (v : BigKey Ω k) (e : s≠t)
include e in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem other_up : (ascend (some t) v).face (some s)=v.face (some s) :=
  set_else (show some s ≠ some t by simpa using e) true _
include e in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem other_down (b : mayDrop (some t) v) : (descend (some t) v b).face (some s)=v.face (some s) :=
  set_else (show some s ≠ some t by simpa using e) false _
include e in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem may_swap : mayDrop (some s) (ascend (some t) v) ↔ mayDrop (some s) v := by
  rw [mayDrop,other_up s t v e,mayDrop]
  have b : (ascend (some t) v).pos (some s) = v.pos (some s) := by
    change shove v.pos (spike (some t)) (some s)=_
    simp [shove,spike_inner,Ne.symm e]
  rw [b]
include e in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem drop_swap (b : mayDrop (some s) v) (a : mayDrop (some s) (ascend (some t) v)) :
    ascend (some t) (descend (some s) v b) = descend (some s) (ascend (some t) v) a := by
  apply Key.ext
  · exact set_swap (show some t ≠ some s by simpa using e.symm) _ _ _
  funext i
  simp only [ascend,descend,shove]
  omega
end
end
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable [hp : Fact p.Prime] [Mesh p] (D : Scale p) (h : Valid Ω p)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem back_swap (s t : Blocks Ω k) (e : t≠s) :
    Commute (back D h (some s)) (front D h (some t)) := by
  apply op_ext
  intro x v
  apply mul_left_cancel₀ (((machine k h).space D).nz v)
  change ((machine k h).space D).get _ v=((machine k h).space D).get _ v
  rw [mul_apply_eq_comp,mul_apply_eq_comp,back_get,front_get,back_get]
  by_cases b : mayDrop (some s) v
  · have r := (may_swap s t v e.symm).mpr b
    rw [dite_eq_left b,dite_eq_left r,front_get,other_down t s v e,drop_swap s t v e.symm b r]
    split
    · rw [mul_zero]
    rw [mul_left_comm]
  have t := mt (may_swap s t v e.symm).mp b
  rw [dite_eq_right b,dite_eq_right t,mul_zero,ite_self]
end
end
section
noncomputable section
variable {Ω : Spec}
variable {k p : ℕ}
variable [hp : Fact p.Prime] [Mesh p] (D : Scale p) (h : Valid Ω p)
variable (i : Big Ω k)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem width_all {i : Big Ω k} {j : Term Ω k} (b : amp j i ≠ 0) :
    amp j none ≤ spike i none := by
  rw [spike_none]
  cases i
  · rcases j with a|(s|(⟨t,v⟩|_))
    · rw [free_none];simp
    · simp [amp,atom,Ω.T.Kgt.le]
    · simp [amp,tie,atom,inside,Ω.T.Kgt.le]
    simp [amp,atom]
  exact b_width b
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def target (B : BandFace Ω k) (P : ℤ → Prop) (i : Big Ω k) :=
  strip (K:=ℂ_[p]) (below B i) (fun n => P (n+spike i none))
variable (B : BandFace Ω k) (P : ℤ → Prop) (x : Box ℂ_[p] (BigKey Ω k))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem strip_diff (m : Monotone P) (e : x∈strip B P) :
    diffFine (machine k h) D i x ∈ target (p:=p) B P i := by
  intro v t
  obtain ⟨a,w,b,g,r⟩ := diff_witnessFine (machine k h) D i x v t
  have l : B w.face ∧ P (w.pos none) := e w b
  refine ⟨⟨a,by rw [g] at l;exact l.1⟩,m (a:=w.pos none) ?_ l.2⟩
  rcases r with r|⟨j,y,r⟩
  · rw [r]
    omega
  rw [r,shove]
  have := width_all y
  omega
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem strip_back (e : x∈target (p:=p) B P i) :
    back D h i x∈strip B P := by
  intro v t
  have a := mt (row_zero ((machine k h).space D) _ _).mp t
  rw [back_get] at a
  split at a
  next b =>
    have m := mt (row_zero _ _ _).mpr (right_ne_zero_of_mul a)
    have l : below B i (descend i v b).face ∧
        P ((descend i v b).pos none+spike i none) := e _ m
    exact ⟨by simpa only [descend,set_twice,set_no b.1] using l.1.2,
      by simpa only [descend,sub_add_cancel] using l.2⟩
  exact (a rfl).elim
end
end
section
noncomputable section
variable {Ω : Spec} [dv : Fact (Divisible Ω)]
variable {k p : ℕ}
variable [hp : Fact p.Prime] [Mesh p] (D : Scale p) (h : Valid Ω p)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
abbrev outerD (k : ℕ) := diffFine (machine k h) D none
variable (B : BandFace Ω k)
set_option maxRecDepth 20000 in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def toric : Principal (fun _ : Unit => outerD D h k) univ
    (strip B (fun t => Ω.T.K≤t)) (fun _ => target (p:=p) B (fun t => Ω.T.K≤t) none) where
  L _ := front D h none
  A _ := back D h none
  a := invRate D (none : Big Ω k)
  b := errRate D (none : Big Ω k)
  pa := inv_nonneg D (none : Big Ω k)
  pb := (err_pos D (none : Big Ω k)).le
  one := inv_le D (none : Big Ω k)
  gap := strict_gap D (none : Big Ω k)
  closed := wall_closed _
  comm _ _ _ _ := Commute.refl _
  maps _ _ x e := strip_diff D h none B _ x (fun _ _ d t => le_trans t d) e
  lifts _ _ x e := strip_back D h none B _ x e
  norm _ _ := back_norm D h none
  error _ _ x := front_error D h none x
  undo _ _ w e := by
    apply front_back D h none
    intro v b
    have t := (e v b).2
    change Ω.T.K≤v.pos none + (spike none none:ℤ) at t
    rw [spike_none,ite_eq_left rfl] at t
    exact ⟨(e v b).1.1,by omega⟩
  proj _ _ := back_front D h none
  swap _ _ _ _ b := (b (Subsingleton.elim _ _)).elim
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem toric_solve (x : Box ℂ_[p] (BigKey Ω k)) (e : x∈strip (below B none) (fun t => 0≤t)) :
    ∃ y∈strip B (fun t => Ω.T.K≤t), ‖y‖≤‖x‖ ∧ outerD D h k y=x := by
  have := box_ultra (I:=BigKey Ω k) (K:=ℂ_[p])
  have t : x∈target (p:=p) B (fun t => Ω.T.K≤t) none := by
    intro v b
    refine ⟨(e v b).1,?_⟩
    change Ω.T.K≤v.pos none + (spike none none:ℤ)
    rw [spike_none,ite_eq_left rfl]
    have a : 0≤v.pos none := (e v b).2
    omega
  obtain ⟨y,m,a,b⟩ := (toric D h B).control.solve (v:=fun _ => x)
    ⟨fun _ _ => t,fun _ _ _ _ => rfl⟩ (norm_nonneg x) (fun _ _ => le_rfl)
  exact ⟨y,m,a,b () (mem_univ _)⟩
end
end
section
noncomputable section
variable {Ω : Spec} [dv : Fact (Divisible Ω)]
variable {k p : ℕ}
variable [hp : Fact p.Prime] [Mesh p] (D : Scale p) (h : Valid Ω p)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
abbrev derivs (k : ℕ) (t : Blocks Ω k) := diffFine (machine k h) D (some t)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
abbrev outputs (B : BandFace Ω k) (P : ℤ → Prop) (t : Blocks Ω k) :=
  target (p:=p) B P (some t)
variable (B : BandFace Ω k) (P : ℤ → Prop) (S : Finset (Blocks Ω k))
set_option maxRecDepth 20000 in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def regime (m : Monotone P) :
    Principal (derivs D h k) S (strip B P) (outputs (p:=p) B P) where
  L t := front D h (some t)
  A t := back D h (some t)
  a := invRate D (some ((0,Ω.anchor) : Blocks Ω k))
  b := errRate D (some ((0,Ω.anchor) : Blocks Ω k))
  pa := inv_nonneg D (some ((0,Ω.anchor) : Blocks Ω k))
  pb := (err_pos D (some ((0,Ω.anchor) : Blocks Ω k))).le
  one := inv_le D (some ((0,Ω.anchor) : Blocks Ω k))
  gap := strict_gap D (some ((0,Ω.anchor) : Blocks Ω k))
  closed := wall_closed _
  comm i _ j _ := diff_swapFine (machine k h) D (some i) (affine_ready _ _) (some j)
  maps i _ x e := strip_diff D h (some i) B P x m e
  lifts i _ x e := strip_back D h (some i) B P x e
  norm i _ := back_norm D h (some i)
  error i _ x := front_error D h (some i) x
  undo i _ w a := front_back D h (some i) w (fun v b => ⟨(a v b).1.1,inner_nonneg _ _⟩)
  proj i _ := back_front D h (some i)
  swap i _ j _ := back_swap D h i j
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem affine_solve (m : Monotone P) {v : Blocks Ω k → Box ℂ_[p] (BigKey Ω k)}
    (a : Fits (derivs D h k) S (outputs (p:=p) B P) v) {M : ℝ} (u : 0≤M)
    (l : Minor S v M) :
    ∃ x∈strip (K:=ℂ_[p]) B P, ‖x‖≤M ∧ ∀ i∈S, derivs D h k i x = v i := by
  have := box_ultra (I:=BigKey Ω k) (K:=ℂ_[p])
  exact (regime D h B P S m).control.solve a u l
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem affine_correct (m : Monotone P) {x : Box ℂ_[p] (BigKey Ω k)} (e : x∈strip B P)
    {M : ℝ} (u : 0≤M) (l : ∀ i∈S, ‖derivs D h k i x‖ ≤ M) :
    ∃ y∈strip B P, ‖x-y‖≤M ∧ ∀ i∈S, derivs D h k i y=0 := by
  have := box_ultra (I:=BigKey Ω k) (K:=ℂ_[p])
  exact (regime D h B P S m).control.correct e u l
end
end
section
noncomputable section
variable {Ω : Spec} [dv : Fact (Divisible Ω)]
variable {k p : ℕ}
variable (x : BigKey Ω k)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def lowerTorus : BigKey Ω k where
  face := setAt none false x.face
  pos v := x.pos v - (spike none v:ℤ)
  valid := by
    rintro (_|t)
    · exact Or.inl rfl
    right
    simpa only [set_else (show some t ≠ (none : Big Ω k) by simp),spike_inner,
      reduceCtorEq,ite_false,Nat.cast_zero,sub_zero] using ascending x t
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem pre_none : (lowerTorus x).face none=false := set_self none false x.face
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem pre_pos : (lowerTorus x).pos none=x.pos none-Ω.T.K := by
  simp [lowerTorus,spike_none]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem pre_post (e : x.face none=false) : lowerTorus (ascend none x)=x := by
  apply Key.ext
  · simp only [lowerTorus,ascend,raised,set_twice,set_no e]
  funext i
  simp only [lowerTorus,ascend,shove,add_sub_cancel_right]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem post_pre (e : x.face none=true) : ascend none (lowerTorus x)=x := by
  apply Key.ext
  · simp only [lowerTorus,ascend,raised,set_twice,set_no e]
  funext i
  simp only [lowerTorus,ascend,shove,sub_add_cancel]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def ceilingCost (Ω : Spec) (k : ℕ) := Ω.T.V*Ω.T.K + Fintype.card (Big Ω k)*195*Ω.T.L
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem pre_cost : totalCost (lowerTorus x) ≤ totalCost x + ceilingCost Ω k := by
  have b (s) : (lowerTorus x).pos (some s)=x.pos (some s) := by
    simp [lowerTorus,spike_inner]
  have u := correction_bound (lowerTorus x)
  simp only [totalCost,degree,level,Fintype.sum_option,gain,pre_pos,b,ceilingCost]
  have hv : (x.pos none-Ω.T.K).natAbs ≤ (x.pos none).natAbs+Ω.T.K := by omega
  have a := Nat.mul_le_mul_left Ω.T.V hv
  rw [mul_add] at a
  omega
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem only_high {j : Term Ω k} (e : j≠chief none) : amp j none ≤ mult Ω.T.p := by
  rcases j with a | (_| (⟨i,v⟩|_))
  · rw [free_none];exact Nat.zero_le _
  · simp [amp,atom]
  · simp [amp,tie,atom,inside]
  exact (e rfl).elim
end
end
section
noncomputable section
variable {Ω : Spec} [dv : Fact (Divisible Ω)]
variable {k p : ℕ}
variable [hp : Fact p.Prime] [Mesh p] (D : Scale p) (h : Valid Ω p)
variable (x : Box ℂ_[p] (BigKey Ω k))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def preData (v : BigKey Ω k) :=
  if v.face none then (amount D (none : Big Ω k))⁻¹*
    ((machine k h).space D).get x (lowerTorus v) else 0
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem pre_bound (v : BigKey Ω k) :
    ‖preData D h x v‖ ≤ ‖((machine k h).space D).val v‖ *
      (baseFine D^(100*Ω.T.L)*(baseFine D^(ceilingCost Ω k)*‖x‖)) := by
  have r := base_posFine D
  rw [preData]
  split
  · rw [norm_mul,amount_norm D h]
    apply (mul_le_mul_of_nonneg_left (((machine k h).space D).size x (lowerTorus v))
      (show 0 ≤ baseFine D ^ (100*Ω.T.L) by positivity)).trans
    rw [ChartFine.norm_space,ChartFine.norm_space,totalCost_eq,totalCost_eq,mul_left_comm (baseFine D^totalCost v),
      ← mul_assoc (baseFine D^totalCost v),← pow_add]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (base_largeFine D).le (pre_cost v)) (norm_nonneg _))
      (by positivity)
  rw [norm_zero]
  positivity
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def takePre := ((machine k h).space D).build (preData D h x) (pre_bound D h x)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem pre_read (v : BigKey Ω k) :
    ((machine k h).space D).get (takePre D h x) v=preData D h x v := by
  rw [takePre,Weight.build_get]
end
end
section
noncomputable section
variable {Ω : Spec} [dv : Fact (Divisible Ω)]
variable {k p : ℕ}
variable [hp : Fact p.Prime] [Mesh p] (D : Scale p) (h : Valid Ω p)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def BoundedAt (n : ℤ) (x : Box ℂ_[p] (BigKey Ω k)) :=
  ∀ v, x v ≠ 0 → n ≤ v.pos none
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem light {n : ℤ} {x : Box ℂ_[p] (BigKey Ω k)} (g : BoundedAt n x)
    (f : Big Ω k → Bool) (u : Big Ω k → ℤ) (a : u none<n) :
    read (((machine k h).space D).get x) f u=0 := by
  by_contra t
  obtain ⟨w,y,_,b⟩ := read_witness _ _ t
  have := g w y
  rw [b] at this
  omega
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem alone {n : ℤ} {x : Box ℂ_[p] (BigKey Ω k)} (g : BoundedAt n x)
    (v : BigKey Ω k) (e : v.pos none + mult Ω.T.p < n) (r : v.face none=false) :
    ((machine k h).space D).get (outerD D h k x) v =
      amount D (none : Big Ω k)*((machine k h).space D).get x (ascend none v) := by
  classical
  rw [outerD,diff_getFine,r,ite_eq_right Bool.false_ne_true,direct,light D h g _ _ (by omega),
    mul_zero,zero_add,sum_eq_single (chief none)]
  · rw [leg]
    exact congrArg (_*·) (read_valid _ (ascend none v).valid)
  · intro j _ t
    have := only_high t
    rw [leg,light D h g _ _ (by rw [shove];omega),mul_zero]
  simp
end
end
section
noncomputable section
variable {Ω : Spec} [dv : Fact (Divisible Ω)]
variable {k p : ℕ}
variable [hp : Fact p.Prime] [Mesh p] (D : Scale p) (h : Valid Ω p)
variable (B : BandFace Ω k) {n : ℤ} {x : Box ℂ_[p] (BigKey Ω k)}
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
abbrev since (n t : ℤ) := n ≤ t
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
abbrev slab (p : ℕ) [Fact p.Prime] [Mesh p] (B : BandFace Ω k) (n : ℤ) :=
  strip (K:=ℂ_[p]) B (since n)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem bound_of (a : x∈slab p B n) : BoundedAt n x := fun v e => (a v e).2
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem pre_mem (a : x∈slab p (below B none) n) :
    takePre D h x ∈ slab p B (n+Ω.T.K) := by
  intro v e
  have m := mt (row_zero ((machine k h).space D) _ _).mp e
  rw [pre_read,preData] at m
  split at m
  next b =>
    have y := mt (row_zero _ _ _).mpr (right_ne_zero_of_mul m)
    have t := a _ y
    have l : n ≤ (lowerTorus v).pos none := t.2
    rw [pre_pos] at l
    exact ⟨by simpa only [lowerTorus,set_twice,set_no b] using t.1.2,by unfold since;omega⟩
  exact (m rfl).elim
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem slab_output (a : x∈slab p B (n+Ω.T.K)) :
    outerD D h k x ∈ slab p (below B none) n := by
  have l := strip_diff D h none B (since (n+Ω.T.K)) x (fun _ _ e t => le_trans t e) a
  intro v e
  have r := l v e
  have t : n+Ω.T.K≤v.pos none+(spike none none:ℤ) := r.2
  rw [spike_none,ite_eq_left rfl] at t
  exact ⟨r.1,by unfold since;omega⟩
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem residual (a : x∈slab p (below B none) n) :
    x-outerD D h k (takePre D h x) ∈ slab p (below B none) (n+1) := by
  have b := pre_mem D h B a
  have l := (slab p (below B none) n).sub_mem a (slab_output D h B b)
  intro v e
  have m := l v e
  refine ⟨m.1,?_⟩
  unfold since
  by_contra c
  have f := m.1.1
  have := Ω.T.Kgt
  have r := alone D h (bound_of B b) v (by omega) f
  have j : (ascend none v).face none = true := set_self none true v.face
  rw [pre_read,preData,ite_eq_left j,pre_post v f,mul_inv_cancel_left₀ (amount_nz _ _)] at r
  exact e (sub_eq_zero.mpr ((row_same _ _ _ _).mp r).symm)
end
end
section
noncomputable section
variable {Ω : Spec} [dv : Fact (Divisible Ω)]
variable {k p : ℕ}
variable [hp : Fact p.Prime] [Mesh p] (D : Scale p) (h : Valid Ω p)
variable {n : ℤ} {x : Box ℂ_[p] (BigKey Ω k)}
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem drops_more (g : BoundedAt n x) (m : ∀ v, x v≠0 → v.face none=true)
    (e : outerD D h k x=0) : BoundedAt (n+1) x := by
  intro v b
  by_contra r
  have := Ω.T.Kgt
  have t := alone D h g (lowerTorus v) (by rw [pre_pos];omega) (pre_none v)
  rw [e,Weight.get_zero,post_pre _ (m v b)] at t
  exact b ((row_zero _ _ _).mp ((mul_eq_zero.mp t.symm).resolve_left (amount_nz D _)))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem toric_kernel (g : BoundedAt n x) (m : ∀ v, x v≠0 → v.face none=true)
    (e : outerD D h k x=0) : x=0 := by
  have r (j : ℕ) : BoundedAt (n+j) x := by
    induction j with
    | zero => simpa only [Nat.cast_zero,add_zero] using g
    | succ j y =>
      rw [Nat.cast_succ,← add_assoc]
      exact drops_more D h y m e
  apply box_ext
  intro v
  change x v=0
  by_contra b
  have t := r (v.pos none-n+1).toNat v b
  omega
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem outer_keeps_bound (g : BoundedAt n x) (i : Blocks Ω k) :
    BoundedAt (n-mult Ω.T.p) (derivs D h k i x) := by
  intro v b
  obtain ⟨_,w,c,_,r⟩ := diff_witnessFine (machine k h) D (some i) x v b
  have l := g w c
  rcases r with r | ⟨j,y,r⟩
  · rw [r] at l
    omega
  rw [r,shove] at l
  have := b_width y
  omega
end
end
section
noncomputable section
variable {Ω : Spec} [dv : Fact (Divisible Ω)]
variable {k p : ℕ}
variable [hp : Fact p.Prime] [Mesh p] (D : Scale p) (h : Valid Ω p)
variable (B : BandFace Ω k) {n : ℤ} {x : Box ℂ_[p] (BigKey Ω k)}
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem weaken_slab {r : ℤ} (a : x∈slab p B n) (e : r ≤ n) : x∈slab p B r :=
  fun v b => ⟨(a v b).1,e.trans (a v b).2⟩
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem solve_neg (m : ℕ) (a : x∈slab p (below B none) (-(m:ℤ))) :
    ∃ y∈slab p B (-(m:ℤ)+Ω.T.K), outerD D h k y=x := by
  induction m generalizing x with
  | zero =>
    simp only [Nat.cast_zero,neg_zero,zero_add] at a ⊢
    obtain ⟨y,b,_,e⟩ := toric_solve D h B x a
    exact ⟨y,b,e⟩
  | succ m ih =>
    have r := residual D h B a
    rw [show -(↑(m+1):ℤ)+1= -(m:ℤ) by omega] at r
    obtain ⟨y,b,e⟩ := ih r
    exact ⟨y+takePre D h x,(slab p B _).add_mem (weaken_slab B b (by omega)) (pre_mem D h B a),
      by rw [map_add,e,sub_add_cancel]⟩
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem all_slab (a : x∈slab p (below B none) n) :
    ∃ y∈slab p B (min n 0+Ω.T.K), outerD D h k y=x := by
  have t : -(↑(-n).toNat:ℤ)=min n 0 := by omega
  rw [← t]
  exact solve_neg D h B _ (weaken_slab _ a (by omega))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def Relative (x : Box ℂ_[p] (BigKey Ω k)) := ∀ i, derivs D h k i x=0
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem pre_relative (a : x∈slab p B n) (b : ∀ f, B f → f none=true)
    (r : Relative D h (outerD D h k x)) :
    Relative D h x := by
  intro i
  have t := outer_keeps_bound D h (bound_of B a) i
  apply toric_kernel D h t
  · intro v e
    obtain ⟨_,w,c,g,_⟩ := diff_witnessFine (machine k h) D (some i) x v e
    have m := b _ (a w c).1
    rw [g,raised,set_else (show (none : Big Ω k) ≠ some i from by simp)] at m
    exact m
  have g : Commute (outerD D h k) (derivs D h k i) :=
    diff_swapFine _ _ _ (affine_ready _ _) _
  rw [← mul_apply_eq_comp,g.eq,mul_apply_eq_comp]
  exact r i
end
end
section
noncomputable section
variable {Ω : Spec} [dv : Fact (Divisible Ω)]
variable {k p : ℕ}
variable [hp : Fact p.Prime] [Mesh p] (D : Scale p) (h : Valid Ω p)
variable {I K : Type} [NontriviallyNormedField K] {T : Op K I}
open Classical in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem trim (h : Tail T) (x : Box K I) {ε : ℝ} (e : 0<ε) :
    ∃ s : Finset I, ∃ y : Box K I, (∀ i, y i=if i∈s then T x i else 0) ∧
      ‖T x-y‖ < ε := by
  classical
  obtain ⟨s,l⟩ := h (ε/(‖x‖+1)) (by positivity)
  refine ⟨s,truncate T s x,trunc_apply _ _ _,?_⟩
  have a := ((T-truncate T s).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (trunc_le (by positivity) l) (norm_nonneg _))
  apply a.trans_lt
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity),mul_add,mul_one]
  exact lt_add_of_pos_right _ e
variable (B : BandFace Ω k) (x : Box ℂ_[p] (BigKey Ω k))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem trim_slab (e : ∀ v, (machine k h).frob D x v≠0 → B v.face)
    {ε : ℝ} (t : 0<ε) :
    ∃ n : ℤ, ∃ y∈slab p B n, ‖(machine k h).frob D x-y‖ < ε := by
  classical
  obtain ⟨s,y,b,l⟩ := trim ((machine k h).tight D).outer x t
  refine ⟨-↑(s.sup depth),y,?_,l⟩
  intro v j
  rw [b] at j
  split at j
  next u =>
    have d : depth v ≤ s.sup depth := le_sup u
    refine ⟨e v j,?_⟩
    rw [depth] at d
    unfold since
    omega
  exact (j rfl).elim
end
end
section
noncomputable section
variable {Ω : Spec} [dv : Fact (Divisible Ω)]
variable {k p : ℕ}
variable [hp : Fact p.Prime] [Mesh p] (D : Scale p) (h : Valid Ω p)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem fee (k : ℕ) : ∃ C : ℝ, 1≤C ∧ ∀ i, ‖derivs D h k i‖ ≤ C := by
  classical
  let g := fun i => ‖derivs D h k i‖
  refine ⟨1+∑ i,g i,le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _),?_⟩
  exact fun i => (single_le_sum (f:=g) (fun j _ => norm_nonneg _) (mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)
variable {x : Box ℂ_[p] (BigKey Ω k)} (B : BandFace Ω k)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem approximate_rel (e : ∃ w, (machine k h).frob D w=x)
    (a : ∀ v, x v≠0 → B v.face) (r : Relative D h x) {ε : ℝ} (t : 0<ε) :
    ∃ n, ∃ y∈slab p B n, Relative D h y ∧ ‖x-y‖<ε := by
  obtain ⟨C,b,u⟩ := fee D h k
  have c := zero_lt_one.trans_le b
  obtain ⟨w,g⟩ := e
  obtain ⟨n,y,m,l⟩ := trim_slab D h B w (by rw [g];exact a)
    (show 0<ε/2/C by positivity)
  rw [g] at l
  have j := (lt_div_iff₀' c).mp l
  have q (i) : ‖derivs D h k i y‖ ≤ ε/2 := by
    have v := (((derivs D h k i).le_opNorm (x-y)).trans
      (mul_le_mul_of_nonneg_right (u i) (norm_nonneg _))).trans j.le
    rwa [map_sub,r i,zero_sub,norm_neg] at v
  obtain ⟨v,z,f,d⟩ := affine_correct D h B (since n) univ
    (fun _ _ e t => le_trans t e) m (show 0≤ε/2 by positivity) (fun i _ => q i)
  have := box_ultra (K:=ℂ_[p]) (I:=BigKey Ω k)
  have yx := (le_mul_of_one_le_left (norm_nonneg _) b).trans j.le
  have o := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le yx f)
  rw [sub_add_sub_cancel] at o
  exact ⟨n,v,z,fun i => d i (mem_univ _),o.trans_lt (half_lt_self t)⟩
end
end
section
noncomputable section
variable {Ω : Spec} [dv : Fact (Divisible Ω)]
variable {k p : ℕ}
variable [hp : Fact p.Prime] [Mesh p] (D : Scale p) (h : Valid Ω p)
variable (B : BandFace Ω k) {x : Box ℂ_[p] (BigKey Ω k)}
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem dense_rel (b : ∀ f, B f → f none=true)
    (e : ∃ w, (machine k h).frob D w=x)
    (a : Marked (below B none) x) (r : Relative D h x) :
    ∀ ε : ℝ, 0<ε → ∃ y∈Stay Set.univ (derivs D h k) B, ‖x-outerD D h k y‖<ε := by
  intro ε t
  obtain ⟨n,v,g,c,l⟩ := approximate_rel D h _ e a r t
  obtain ⟨y,u,m⟩ := all_slab D h B g
  have j := pre_relative D h B u b (by rw [m];exact c)
  exact ⟨y,(stay_iff _ _ _ _).mpr
    ⟨fun i e => (u i e).1,fun i _ => j i⟩,by rw [m];exact l⟩
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
abbrev bigRoots (k : ℕ) (z : ℂ_[p]) := Root ((machine k h).frob D) z
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem toric_onto (b : ∀ f, B f → f none=true)
    {z : ℂ_[p]} (hz : z≠0) (g : x∈bigRoots D h k z)
    (a : Marked (below B none) x) (r : Relative D h x) :
    ∃ y∈bigRoots D h k z, Marked B y ∧ Relative D h y ∧ outerD D h k y=x := by
  have := box_ultra (K:=ℂ_[p]) (I:=BigKey Ω k)
  have := R45.eig_finiteFine (machine k h) D hz
  obtain ⟨⟨R⟩,e⟩ := focus ((machine k h).approx D) hz
  have l := dense_rel D h B b (e x g) a r
  obtain ⟨y,u,m,t⟩ := spot_range R g (wide_link h D k none) _
    (stay_proj R (section_frobFine (machine k h) D B)
      (S:=Set.univ) (A:=derivs D h k) (fun i _ => wide_link h D k (some i))) l
  rw [stay_iff] at u
  exact ⟨y,m,u.1,fun i => u.2 i (Set.mem_univ _),t⟩
end
end
section
noncomputable section
variable {Ω : Spec} [dv : Fact (Divisible Ω)]
variable {k p : ℕ}
variable [hp : Fact p.Prime] [Mesh p] (D : Scale p) (h : Valid Ω p)
variable (B : BandFace Ω k) {x : Box ℂ_[p] (BigKey Ω k)}
    {S : Finset (Blocks Ω k)} {t : Blocks Ω k}
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem affine_pre (d : t∉S) (a : Marked (below B (some t)) x)
    (e : ∀ i∈S, derivs D h k i x=0) :
    ∃ y, Marked B y ∧ (∀ i∈S, derivs D h k i y=0) ∧ derivs D h k t y=x := by
  classical
  let v (i : Blocks Ω k) := if i=t then x else 0
  have m (i) (hi : i∈S) : v i=0 := ite_eq_right (show i≠t from fun j => d (j ▸ hi))
  have w : v t=x := ite_eq_left rfl
  have u : Fits (derivs D h k) (insert t S) (outputs (p:=p) B (fun _ => True)) v := by
    constructor
    · intro i hi
      rcases mem_insert.mp hi with b | b
      · subst i
        rw [w]
        exact fun j hj => ⟨a j hj,trivial⟩
      rw [m i b]
      exact Submodule.zero_mem _
    intro i hi j hj
    rcases mem_insert.mp hi with c'|b <;> rcases mem_insert.mp hj with c|c
    · rw [c,c']
    · subst i
      rw [w,e _ c,m _ c,map_zero]
    · subst j
      rw [w,e _ b,m _ b,map_zero]
    rw [m _ b,m _ c,map_zero,map_zero]
  have z : Minor (insert t S) v ‖x‖ := by
    intro i _
    simp only [v]
    split
    · exact le_rfl
    simp
  obtain ⟨y,r,_,g⟩ := affine_solve D h B (fun _ => True) _ (fun _ _ _ _ => trivial)
    u (norm_nonneg x) z
  exact ⟨y,fun i b => (r i b).1,fun i b => (g i (mem_insert_of_mem b)).trans (m _ b),
    (g t (mem_insert_self _ _)).trans w⟩
end
end
section
noncomputable section
variable {Ω : Spec} [dv : Fact (Divisible Ω)]
variable {k p : ℕ}
variable [hp : Fact p.Prime] [Mesh p] (D : Scale p) (h : Valid Ω p)
variable (B : BandFace Ω k) {x : Box ℂ_[p] (BigKey Ω k)}
    {S : Finset (Blocks Ω k)} {t : Blocks Ω k}
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem relative_onto {z : ℂ_[p]} (hz : z≠0) (g : x∈bigRoots D h k z)
    (d : t∉S) (a : Marked (below B (some t)) x)
    (e : ∀ i∈S, derivs D h k i x=0) :
    ∃ y∈bigRoots D h k z, Marked B y ∧ (∀ i∈S, derivs D h k i y=0) ∧
      derivs D h k t y=x := by
  have := box_ultra (K:=ℂ_[p]) (I:=BigKey Ω k)
  obtain ⟨R⟩ := (focus ((machine k h).approx D) hz).1
  obtain ⟨v,b,c,r⟩ := affine_pre D h B d a e
  have l : v∈Stay (S : Set (Blocks Ω k)) (derivs D h k) B := (stay_iff _ _ _ _).mpr ⟨b,c⟩
  have u := stay_proj R (section_frobFine (machine k h) D B)
      (A:=derivs D h k) (fun i _ => wide_link h D k (some i)) v l
  rw [stay_iff] at u
  exact ⟨_,R.into v,u.1,u.2,by
    exact (R.follows (A:=derivs D h k t) (wide_link h D k (some t)) v).symm.trans
      ((congrArg R.P r).trans (R.fix _ g))⟩
end
end
end GLPrime.DW
end
