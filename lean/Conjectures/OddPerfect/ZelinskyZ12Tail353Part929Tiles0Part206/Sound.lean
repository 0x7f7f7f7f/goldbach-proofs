import Mathlib
import Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Tiles0Part206.Run

namespace Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Tiles0Part206

theorem clipped (m i b : Nat) :
    (m % (1 <<< b)).testBit i = (decide (i < b) && m.testBit i) := by
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_mod_two_pow]

theorem filled (i b : Nat) :
    ((1 <<< b)-1 : Nat).testBit i = decide (i < b) := by
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]

namespace Low132
def expected (p : Nat) : Nat :=
  if 1431655765 % p = 0 then 1 ||| (1 <<< (p/2)) else 1 <<< (p/2)

def maskOk (p : Nat) : Bool :=
  1 < p && p ≤ 65537 && p % 2 == 1 &&
    marker p % (1 <<< p) == expected p &&
    ((marker p >>> p) % (1 <<< 16384)) == marker p % (1 <<< 16384)

theorem periodic {w p i : Nat} (hp : 0 < p) (hi : i < 16384+p)
    (h : (w >>> p) % (1 <<< 16384) = w % (1 <<< 16384)) :
    w.testBit i = w.testBit (i % p) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases lt : i < p
    · rw [Nat.mod_eq_of_lt lt]
    let j := i-p
    have hj : j < 16384 := by omega
    have he : i = p+j := by omega
    have hm : w.testBit (p+j) = w.testBit j := by
      have hh := congrArg (fun n : Nat => n.testBit j) h
      simpa only [clipped,decide_eq_true hj,Bool.true_and,
        Nat.testBit_shiftRight] using hh
    have ht : i % p = j % p := by rw [he,Nat.add_comm,Nat.add_mod_right]
    rw [ht,← ih j (by omega) (by omega),he,hm]

end Low132

namespace Z12Direct
open Z12NeighborScan
open Low132 (delta seed)
open Adaptive157 (packets walk)
variable {checker : Nat → Bool} {f a m k : Nat}


private theorem hit (h : walk checker f a m = true) (ha : a ≤ k)
    (hm : m.testBit (k-a) = true) : checker k = true := by
  induction f generalizing a m with
  | zero =>
    rw [walk,Nat.beq_eq] at h
    rw [h,Nat.zero_testBit] at hm
    contradiction
  | succ f ih =>
    rw [walk] at h
    simp only [Bool.or_eq_true,Nat.beq_eq,Bool.and_eq_true] at h
    rcases h with he|⟨⟨ht,hp⟩,hc⟩
    · rw [he,Nat.zero_testBit] at hm
      contradiction
    change m % (1 <<< delta m) = 0 at ht
    rw [Nat.shiftLeft_eq,Nat.one_mul] at ht
    have hl : a + delta m ≤ k := by
      apply Nat.le_of_not_gt
      intro hn
      have hz := congrArg (fun x : Nat => x.testBit (k-a)) ht
      simp only [Nat.testBit_mod_two_pow,Nat.zero_testBit,hm,
        decide_eq_true (show k-a < delta m by omega)] at hz
      contradiction
    rcases Nat.eq_or_lt_of_le hl with he|he
    · rw [← he]
      exact hp
    apply ih hc (by simp only [Nat.add_eq]; omega)
    change (m >>> (delta m+1)).testBit (k-(a+delta m+1)) = true
    rw [Nat.testBit_shiftRight,show delta m+1+(k-(a+delta m+1)) = k-a by omega]
    exact hm

theorem bucket (h : packets checker f a m = true) (ha : a ≤ k) (hb : k < a+512*f)
    (hm : m.testBit (k-a) = true) : checker k = true := by
  induction f generalizing a m with
  | zero => omega
  | succ f ih =>
    rw [packets,Bool.and_eq_true] at h
    rcases Nat.lt_or_ge k (a+512) with hl|hl
    · refine hit h.1 ha ?_
      change (m % (1 <<< 512)).testBit (k-a) = true
      rw [clipped,
        decide_eq_true (show k-a < 512 by omega),Bool.true_and]
      exact hm
    apply ih h.2 hl (by simp only [Nat.add_eq]; omega)
    change (m >>> 512).testBit (k-(a+512)) = true
    rw [Nat.testBit_shiftRight, show 512+(k-(a+512)) = k-a by omega]
    exact hm



variable {n y u v a b j g : ℕ}

theorem direct_sound {d m i z : ℕ} (h : direct d m g z = true) (hi : i < g) :
    ¬ z+d*i ∣ m := by
  induction g generalizing i z with
  | zero => omega
  | succ g ih =>
    rw [direct,Bool.and_eq_true,Nat.ble_eq] at h
    rcases i with _|i
    · rw [Nat.mul_zero,Nat.add_zero]
      intro hd
      exact (show 1 ≤ 0 from (Nat.mod_eq_zero_of_dvd hd) ▸ h.1).not_gt (by decide)
    rw [Nat.mul_succ, Nat.add_comm (d*i), ← Nat.add_assoc]
    exact ih h.2 (by omega)

end Z12Direct

namespace Z12Sprint
open Z12NeighborScan

private def stream (d n w : Nat) : Nat → Nat → Nat
  | 0, i => Nat.mod n (Nat.add w (Nat.mul d i))
  | k+1, i => Nat.mul (Nat.mod n (Nat.add w (Nat.mul d i))) (stream d n w k (i+1))

private theorem positive (x y : Nat) :
    Nat.ble 1 (Nat.mul x y) = (Nat.ble 1 x && Nat.ble 1 y) := by
  rw [Bool.eq_iff_iff,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq,Nat.ble_eq]
  exact ⟨fun h => ⟨Nat.pos_of_mul_pos_right h,Nat.pos_of_mul_pos_left h⟩,
    fun ⟨a,b⟩ => Nat.mul_pos a b⟩

private theorem stream_eq (d n w k i : Nat) :
    Nat.ble 1 (stream d n w k i) = direct d n (k+1) (Nat.add w (Nat.mul d i)) := by
  induction k generalizing i with
  | zero => rw [stream,direct,direct,Bool.and_true]
  | succ k ih =>
    rw [stream,positive,direct,ih]
    simp only [Nat.add_eq,Nat.mul_eq,Nat.mul_succ,Nat.add_assoc]

private theorem nonzero (d n w k : Nat) :
    Nat.ble 1 (stream d n w k 0) = direct d n (k+1) w := by
  rw [stream_eq]
  rfl



set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem p18 (d n w : Nat) : prod18 d n w = stream d n w 17 0 := by
  simp only [prod18,Nat.mul_eq,Nat.mul_assoc]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem p35 (d n w : Nat) : prod35 d n w = stream d n w 34 0 := by
  simp only [prod35,Nat.mul_eq,Nat.mul_assoc]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem p69 (d n w : Nat) : prod69 d n w = stream d n w 68 0 := by
  simp only [prod69,Nat.mul_eq,Nat.mul_assoc]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem p103 (d n w : Nat) : prod103 d n w = stream d n w 102 0 := by
  simp only [prod103,Nat.mul_eq,Nat.mul_assoc]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem p137 (d n w : Nat) : prod137 d n w = stream d n w 136 0 := by
  simp only [prod137,Nat.mul_eq,Nat.mul_assoc]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem run_eq (d n k w : Nat) : run d n k w = direct d n k w := by
  unfold run
  split
  · subst k; rw [p137,nonzero]
  split
  · subst k; rw [p103,nonzero]
  split
  · subst k; rw [p69,nonzero]
  split
  · subst k; rw [p35,nonzero]
  split
  · subst k; rw [p18,nonzero]
  rfl

end Z12Sprint

namespace Z12Summit
open Low132 (marker maskOk expected periodic init seed delta)
open Adaptive157 (packets walk)


def good (p : Nat) : Bool :=
  maskOk p && (1431655765 % p != 0 || 85 % p == 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem wheel_ok : wheel.all good = true := by decide +kernel

def Allows (j : Nat) : Prop :=
  ∀ p : Nat, 1 < p → p ≤ 65537 →
    ¬p ∣ 2*j+1 ∧ (p ∣ 85 → ¬ p ∣ j)

theorem absent {p a i : Nat} (h : good p = true) (h₀ : Allows (a+i)) (hi : i < 16384) :
    (marker p >>> (a % p)).testBit i = false := by
  rw [good,Bool.and_eq_true] at h
  obtain ⟨h,hg⟩ := h
  simp only [maskOk,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h₁,h₂⟩,ho⟩,hm⟩,ht⟩ := h
  have hp : 0 < p := by omega
  have hlow := Nat.mod_lt a hp
  have hx := Nat.mod_lt (a+i) hp
  rw [Nat.testBit_shiftRight, periodic hp (by omega) ht, Nat.mod_add_mod]
  rw [Nat.shiftLeft_eq,Nat.one_mul] at hm
  have hb := congrArg (fun n : Nat => n.testBit ((a+i) % p)) hm
  simp only [Nat.testBit_mod_two_pow,decide_eq_true hx,Bool.true_and] at hb
  rw [hb]
  have hne : p/2 ≠ (a+i) % p := by
    intro he
    refine (h₀ p h₁ h₂).1 ⟨2*((a+i)/p)+1,?_⟩
    rw [Nat.mul_add p,Nat.mul_one,← Nat.mul_assoc p,Nat.mul_comm p 2,Nat.mul_assoc]
    have := Nat.mod_add_div (a+i) p
    omega
  unfold expected
  split
  · rename_i hd
    rw [hd] at hg
    have hmod : 85 % p = 0 := by simpa using hg
    have h0 : 0 ≠ (a+i) % p := by
      intro ht
      exact (h₀ p h₁ h₂).2 (Nat.dvd_of_mod_eq_zero hmod) (Nat.dvd_of_mod_eq_zero ht.symm)
    rw [Nat.testBit_or,show (1:Nat) = 2^0 from rfl,Nat.testBit_two_pow,
      Nat.shiftLeft_eq, Nat.pow_zero,Nat.one_mul,Nat.testBit_two_pow]
    simp [h0,hne]
  · rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
    simp [hne]

theorem init_empty {a i : Nat} (h : Allows (a+i)) (hi : i < 16384) :
    (init wheel a).testBit i = false := by
  suffices hh : ∀ (ps : List Nat) (x : Nat), ps.all good = true → x.testBit i = false →
      (ps.foldl (fun m p => m ||| (marker p >>> (a % p))) x).testBit i = false from
    hh wheel 0 wheel_ok (Nat.zero_testBit i)
  intro ps
  induction ps with
  | nil => exact fun _ _ hx => hx
  | cons p ps ih =>
    intro x hp hx
    rw [List.all_cons,Bool.and_eq_true] at hp
    apply ih _ hp.2
    rw [Nat.testBit_or,absent hp.1 h hi,hx]
    rfl

theorem seed_bit {a i : Nat} (h : Allows (a+i)) (hi : i < 16384) :
    (seed wheel a).testBit i = true := by
  change (((1 <<< 16384)-1) ^^^ (init wheel a % (1 <<< 16384))).testBit i = true
  rw [Nat.testBit_xor,filled,clipped,init_empty h hi,decide_eq_true hi]
  rfl

end Z12Summit

namespace Z12Right
variable {u v : ℕ}
theorem strict_gap {P T : ℕ} (hp : 3 < P) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (he : P*u*v = T*(u-1)*(v-1)+3) : P < T ∧ T < (T-P)*u := by
  have hlt : P*u < T*(u-1) := by
    by_contra! hh
    have hm := Nat.mul_le_mul_right (v-1) hh
    rw [Nat.mul_sub_one (P*u) v] at hm
    have hl := Nat.le_mul_of_pos_right P hu
    have := Nat.le_mul_of_pos_right (P*u) hv
    omega
  have hl : P < T := Nat.lt_of_mul_lt_mul_right
    (hlt.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  rw [Nat.sub_mul]
  rw [Nat.mul_sub_one] at hlt
  omega

end Z12Right

namespace Z12Ridge
def mass (P T a : Nat) :=
  Nat.mul (Nat.mul P a) (Nat.sub (Nat.mul T (Nat.sub a 1)) 3)

variable {P T u v : ℕ}
theorem mass_eq (hv : 1 ≤ v) (hpt : P < T) (ht : T < (T-P)*u)
    (he : P*u*v = T*(u-1)*(v-1)+3) :
    mass P T u = ((T-P)*u-T)*(P*u*v) ∧
    (T*(u-1)-3) % ((T-P)*u-T) = 0 := by
  have hu : 1 ≤ u := by by_contra! h;rw [show u = 0 by omega,mul_zero] at ht;omega
  have hw : ((T-P)*u-T)*v+3 = T*(u-1) := by
    zify [ht.le,hpt.le,hu,hv] at he ⊢
    linarith only [he]
  change P*u*(T*(u-1)-3) = _ ∧ _
  rw [← hw,Nat.add_sub_cancel]
  exact ⟨by ring,Nat.mul_mod_right _ _⟩

end Z12Ridge

namespace Z12Tip
theorem slot {d C w g : ℕ} (hd : 0 < d) (hw : 0 < w)
    (hc : w ≤ g*d) (he : d ∣ w+C) :
    ∃ i < g, w = d-C % d+d*i := by
  have hm := Nat.mod_lt C hd
  have ht : d ∣ w + C % d := by
    apply (Nat.dvd_add_iff_left (dvd_mul_right d (C/d))).mpr
    rw [Nat.add_assoc,Nat.mod_add_div]
    exact he
  obtain ⟨i,hi⟩ := ht
  cases i with
  | zero => rw [Nat.mul_zero] at hi; omega
  | succ i =>
    rw [Nat.mul_succ] at hi
    have h' : d*i < d*g := by rw [Nat.mul_comm d g]; omega
    exact ⟨i,Nat.lt_of_mul_lt_mul_left h',by omega⟩

end Z12Tip

namespace Z12Crest
open Z12Right Z12Ridge

variable {P T d u v B L y b U M k : ℕ}

/-- The first bound on u gives a bound on W = d*u-T.  The resulting
inequality d*u ≤ B*y+W bounds y*u by a quadratic endpoint check.
Putting that back in the mass identity gives the slot count. -/
theorem thickness (hp : 3 < P) (hu : 1 ≤ u) (hv : u < v)
    (he : P*u*v = T*(u-1)*(v-1)+3) (hd : T-P = d)
    (hy : y ≤ b) (hp' : P ≤ B*y) (ht' : T ≤ B*y) (hL : 0 < L) (hr : L ≤ P*u*v)
    (hb : 2*(B*y) ≤ d*U)
    (hM : d*u ≤ B*y+(B*b*U)^2/L → y*u ≤ M)
    (hk : (B*M)^2/L ≤ k) : 0 < d*u-T ∧ d*u-T ≤ k := by
  obtain ⟨hpt,ht⟩ := strict_gap hp hu (by omega) he
  have hq : (T-P)*u < 2*T := by
    apply Nat.lt_of_mul_lt_mul_right (a:=v)
    have h := Nat.mul_le_mul_left T hv
    zify [hpt.le,hu,show 1 ≤ v by omega] at he h ⊢
    linarith only [he,h,Nat.cast_nonneg (α:=ℤ) T]
  obtain ⟨heq,_⟩ := mass_eq (by omega) hpt ht he
  rw [hd] at ht hq heq
  have hu' : u ≤ U := (Nat.lt_of_mul_lt_mul_left
    (hq.trans_le ((Nat.mul_le_mul_left _ ht').trans hb))).le
  have weight {m : ℕ} (hm : y*u ≤ m) : d*u-T ≤ (B*m)^2/L := by
    have hb' : B*y*u ≤ B*m := by rw [mul_assoc];exact Nat.mul_le_mul_left _ hm
    have h₀ := (Nat.mul_le_mul_right u hp').trans hb'
    have h₁ := (Nat.sub_le (T*(u-1)) 3).trans
      ((Nat.mul_le_mul ht' (Nat.sub_le _ _)).trans hb')
    rw [Nat.le_div_iff_mul_le hL]
    refine (Nat.mul_le_mul_left _ hr).trans (heq.symm.le.trans ?_)
    rw [sq]
    exact Nat.mul_le_mul h₀ h₁
  have w := weight (Nat.mul_le_mul hy hu')
  rw [Nat.mul_assoc B] at hM
  exact ⟨Nat.sub_pos_of_lt ht,(weight (hM (by omega))).trans hk⟩

variable {g : ℕ}
theorem impossible (hp : 3 < P) (hu : Odd u) (hv : u < v)
    (he : P*u*v = T*(u-1)*(v-1)+3) (hd : T-P = d)
    (hw : 0 < d*u-T ∧ d*u-T ≤ g*(2*d))
    (hc : Z12Sprint.run (2*d) (T*P-3*d) g (2*d-(T+d) % (2*d)) = true) : False := by
  subst d
  obtain ⟨t,ht⟩ := hu
  have ⟨hpt,hup⟩ := Z12Right.strict_gap hp (by omega) (by omega) he
  have hd := Nat.sub_pos_of_lt hpt
  have hpv := hup.trans (Nat.mul_lt_mul_of_pos_left hv hd)
  have hn : 3*(T-P) ≤ T*P := by
    rw [mul_comm T P]
    exact Nat.mul_le_mul hp.le (Nat.sub_le _ _)
  have hdiv : (T-P)*u-T ∣ T*P-3*(T-P) := by
    refine ⟨(T-P)*v-T,?_⟩
    zify [hup.le,hpv.le,hn,hpt.le,show 1 ≤ u by omega,show 1 ≤ v by omega] at he ⊢
    linear_combination ((T:ℤ)-P)*he
  have h₂ : 2*(T-P) ∣ (T-P)*u-T+(T+(T-P)) := by
    refine ⟨t+1,?_⟩
    rw [← Nat.add_assoc,Nat.sub_add_cancel hup.le,ht]
    ring
  obtain ⟨i,hi,hi'⟩ := Z12Tip.slot (by omega) hw.1 hw.2 h₂
  rw [hi'] at hdiv
  rw [Z12Sprint.run_eq] at hc
  exact Z12Direct.direct_sound hc hi hdiv

end Z12Crest

namespace Z12Summit
variable {a b y u v : ℕ}
theorem select (hl : 125781537 ≤ y) (py : y.Prime) (hg : Nat.gcd 83623935 (y-1) ∣ 3)
    (ha : 125781537+32768*a ≤ y) (hb : y < 125781537+32768*b)
    (p : Covers test 62890768 a b) : ∃ j, y = 2*j+1 ∧ test j = true := by
  obtain ⟨j,hj⟩ := py.odd_of_ne_two (by omega)
  have allowed : Allows j := by
    intro q hq hq'
    constructor
    · rw [← hj]
      intro hd
      rcases (Nat.dvd_prime py).mp hd with h|h <;> omega
    intro h₁ h₂
    have ht : q ∣ y-1 := by rw [hj,Nat.add_sub_cancel]; exact dvd_mul_of_dvd_right h₂ _
    have hd := dvd_trans (Nat.dvd_gcd (dvd_trans h₁ (by decide : 85 ∣ 83623935)) ht) hg
    have h' : q ∣ 1 := Nat.dvd_gcd h₁ hd
    have := Nat.eq_one_of_dvd_one h'
    omega
  let i := (j-62890768)/16384
  let r := 62890768+i*16384
  have hr : r ≤ j := by unfold r i;omega
  have hs : j < r+16384 := by unfold r i;omega
  have hm := seed_bit (show Allows (r+(j-r)) by rwa [Nat.add_sub_of_le hr]) (by omega)
  exact ⟨j,hj,Z12Direct.bucket (p i (by unfold i;omega) (by unfold i;omega)) hr hs hm⟩

theorem exclude (hl : 125781537 ≤ y) (hh : y ≤ 159510953) (hyu : y < u) (huv : u < v)
    (py : y.Prime) (pu : u.Prime) (hg : Nat.gcd 83623935 (y-1) ∣ 3)
    (hR : 15750023506300963959372662311918770804551 ≤ 83623935*y*u*v)
    (ha : 125781537+32768*a ≤ y) (hb : y < 125781537+32768*b)
    (p : Covers test 62890768 a b) : 83623935*y*u*v ≠ 83623936*(y-1)*(u-1)*(v-1)+3 := by
  intro eq
  obtain ⟨j,hj,ok⟩ := select hl py hg ha hb p
  have ho := pu.odd_of_ne_two (by omega)
  have hp : 3 < 83623935*y := by omega
  have hd : 83623936*(y-1)-83623935*y = y-83623936 := by omega
  have hw : 0 < (y-83623936)*u-83623936*(y-1) ∧
      (y-83623936)*u-83623936*(y-1) ≤ 1130971776 := by
    apply Z12Crest.thickness (P:=83623935*y) (T:=83623936*(y-1)) (B:=83623936)
      (U:=632812751) (M:=50470299479197346) hp (by omega) huv eq
      hd hh (by omega) (by omega) (by decide) hR (by omega)
    · intro hc
      have hx := Nat.mul_le_mul_right u (show 42157601 ≤ y-83623936 by omega)
      have hu : u ≤ 316406482 := by norm_num at hc;omega
      exact (Nat.mul_le_mul hh hu).trans (by decide)
    · decide
  apply Z12Crest.impossible (T:=83623936*(y-1)) (g:=18) hp ho huv eq hd
    ⟨hw.1,hw.2.trans (by omega)⟩
  rw [test,Bool.or_eq_true] at ok
  rcases ok with hit|ok
  · have he : y = 158721509 := hj.trans (Nat.beq_eq.mp hit)
    have hp' := py
    rw [he] at hp'
    rcases (Nat.dvd_prime hp').mp (by decide : 4649 ∣ 158721509) with h|h <;> omega
  rw [hj]
  exact ok

end Z12Summit

end Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Tiles0Part206
