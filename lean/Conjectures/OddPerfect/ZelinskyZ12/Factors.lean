import Conjectures.OddPerfect.ZelinskyZ08.Pair
import Mathlib.NumberTheory.LucasPrimality
import Conjectures.OddPerfect.ZelinskyZ12.PrimesA
import Conjectures.OddPerfect.ZelinskyZ12.PrimesB
import Conjectures.OddPerfect.ZelinskyZ12.PrimesC
import Conjectures.OddPerfect.ZelinskyZ12.PrimesD
import Conjectures.OddPerfect.ZelinskyZ12.ProductsA
import Conjectures.OddPerfect.ZelinskyZ12.ProductsD
import Conjectures.OddPerfect.ZelinskyZ12.Tables

-- SPDX-License-Identifier: Apache-2.0

section
namespace Zed12

/- Factor hints are read from the low bits. The checker independently verifies
   primality, divisibility and all other conditions on each extracted number. -/

def tryBlock (n primes bound other : Nat) : Nat :=
  let v := Nat.gcd n primes
  cond (Nat.beq v 1) other (cond (Nat.ble v bound) v 0)

def tryLow (n p other : Nat) : Nat :=
  cond (Nat.beq (Nat.mod n p) 0) p other

def guessLow (n : Nat) : Nat :=
  tryLow n 2 <| tryLow n 3 <| tryLow n 5 <| tryLow n 7 <| tryLow n 11 <|
  tryLow n 13 <| tryLow n 17 <| tryLow n 19 <| tryLow n 23 <| tryLow n 29 <|
  tryLow n 31 <|
  tryBlock n trial6 64 <| tryBlock n trial7 128 <| tryBlock n trial8 256 <|
  tryBlock n trial9 512 <| tryBlock n trial10 1024 <|
  tryBlock n trial11 2048 <| tryBlock n trial12 4096 <|
  tryBlock n trial13 8192 <| tryBlock n trial14 16384 <|
  tryBlock n trial15 32768 <| tryBlock n trial16 65536 <|
  tryBlock n trial17 131072 <| tryBlock n trial18 262144 <|
  tryBlock n trial19 524288 <| tryBlock n trial20 1048576 0

def takeLow (u c : Nat) : Nat :=
  let i := Nat.land c 255
  cond (Nat.beq u 0)
    (Nat.add 1 (Nat.mul 2 (cond (Nat.beq i 255) (Nat.land (Nat.shiftRight c 8) 524287) i)))
    u

def skipLow (u c : Nat) : Nat :=
  cond (Nat.beq u 0) (Nat.shiftRight c (cond (Nat.beq (Nat.land c 255) 255) 27 8)) c

def guessHigh (n a : Nat) : Nat :=
  tryLow n (Nat.add a 1) <| tryLow n (Nat.add a 7) <|
  tryLow n (Nat.add a 11) <| tryLow n (Nat.add a 13) <|
  tryLow n (Nat.add a 17) <| tryLow n (Nat.add a 19) <|
  tryLow n (Nat.add a 23) (Nat.add a 29)

def sizeField (c : Nat) := Nat.land (Nat.shiftRight c 1) 31

def header (c : Nat) := cond (Nat.beq (sizeField c) 31) 10 6

def fieldBits (c : Nat) :=
  cond (Nat.beq (sizeField c) 31)
    (Nat.add 46 (Nat.land (Nat.shiftRight c 6) 15))
    (Nat.add 15 (sizeField c))

def takeHigh (n c : Nat) : Nat :=
  cond (Bool.or (Nat.ble n 1099511627776) (Nat.beq (Nat.land c 1) 0))
    n
    (let b := Nat.shiftLeft 1 (fieldBits c)
     guessHigh n (Nat.mul 30 (Nat.add b (Nat.land (Nat.shiftRight c (header c)) (Nat.sub b 1)))))

def skipHigh (n c : Nat) : Nat :=
  cond (Nat.ble n 1099511627776) c
    (Nat.shiftRight c (cond (Nat.beq (Nat.land c 1) 0) 1 (Nat.add (header c) (fieldBits c))))

def witness (c : Nat) : Nat :=
  cond (Nat.beq (Nat.land c 1) 0) 2
    (cond (Nat.beq (Nat.land c 15) 15)
      (Nat.add 10 (Nat.land (Nat.shiftRight c 4) 1023))
      (Nat.add 3 (Nat.land (Nat.shiftRight c 1) 7)))

def tailCode (c : Nat) : Nat :=
  Nat.shiftRight c (cond (Nat.beq (Nat.land c 1) 0) 1
    (cond (Nat.beq (Nat.land c 15) 15) 14 4))

noncomputable def multiplicity (n p : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun j => j) (fun _ g j =>
      cond (Nat.beq (Nat.mod n (Nat.pow p (Nat.add j 1))) 0) (g (Nat.add j 1)) j)

def smallPart (n : Nat) : Nat :=
  Nat.gcd n (Nat.pow (Nat.gcd n bulk20) 132)

end Zed12
end

section
namespace Zed12

noncomputable section

abbrev TailCheck := ℕ → Bool
abbrev Certify := ℕ → TailCheck → ℕ → Bool
abbrev FactorCheck := (ℕ → Bool) → ℕ → ℕ → ℕ → Bool

/-- The input integer stores concatenated certificates. The continuation
    accounts for the unused suffix without prescribing a parsing rule. -/
def PrimeSpec (pc : Certify) : Prop :=
  ∀ n k c, pc n k c = true → Nat.Prime n ∧ ∃ z, k z = true

def FactorSpec (full : Bool) (k : TailCheck) (g : FactorCheck) : Prop :=
  ∀ test r l c, g test r l c = true → Checks full test (r*l) ∧ ∃ z, k z = true

def proceed (pc : Certify) (full : Bool) (g : FactorCheck) (test : ℕ → Bool)
    (r l : ℕ) (low : Bool) (p c : ℕ) : Bool :=
  let t := multiplicity (cond low l r) p 132 1
  let q := Nat.pow p t
  pc p (fun z =>
    Bool.and (Nat.beq (Nat.mod (cond low l r) q) 0)
      (Bool.and (Bool.or full (test p))
        (g (cond full (expand test p t) test)
          (cond low r (Nat.div r q)) (cond low (Nat.div l q) l) z))) c

theorem restore {r l q : ℕ} {low : Bool}
    (h : Nat.beq (Nat.mod (cond low l r) q) 0 = true) :
    r*l = q * (cond low r (Nat.div r q) * cond low (Nat.div l q) l) := by
  have hd : q ∣ cond low l r := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h)
  cases low with
  | false =>
    change r*l = q*(r/q*l)
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' (show q ∣ r from hd)]
  | true =>
    change r*l = q*(r*(l/q))
    rw [Nat.mul_left_comm, Nat.mul_div_cancel' (show q ∣ l from hd)]

theorem proceed_spec {pc : Certify} {full : Bool} {k : TailCheck} {g : FactorCheck}
    {test : ℕ → Bool} {r l p c : ℕ} {low : Bool}
    (hp : PrimeSpec pc) (hg : FactorSpec full k g)
    (h : proceed pc full g test r l low p c = true) :
    Checks full test (r*l) ∧ ∃ z, k z = true := by
  unfold proceed at h
  obtain ⟨hp', z, hz⟩ := hp _ _ _ h
  rw [Bool.and_eq_true, Bool.and_eq_true] at hz
  obtain ⟨hc, hx⟩ := hg _ _ _ _ hz.2.2
  refine ⟨?_, hx⟩
  rw [restore hz.1]
  exact checks_mul hp' hz.2.1 hc

def stop (full : Bool) (k : TailCheck) (test : ℕ → Bool) (c : ℕ) : Bool :=
  Bool.and (Bool.or (Bool.not full) (test 1)) (k c)

def factorStep (pc : Certify) (full : Bool) (k : TailCheck) (g : FactorCheck) :
    FactorCheck := fun test r l c =>
  cond (Nat.beq (Nat.mul r l) 1)
    (stop full k test c)
    (let low := Bool.not (Nat.beq l 1)
     let u := guessLow l
     proceed pc full g test r l low
       (cond low (takeLow u c) (takeHigh r c))
       (cond low (skipLow u c) (skipHigh r c)))

def factors (pc : Certify) (full : Bool) (k : TailCheck) : ℕ → FactorCheck :=
  Nat.rec (motive := fun _ => FactorCheck)
    (fun test r l c => Bool.and (Nat.beq (Nat.mul r l) 1) (stop full k test c))
    (fun _ g => factorStep pc full k g)

theorem stop_spec {full : Bool} {k : TailCheck} {test : ℕ → Bool} {r l c : ℕ}
    (h : Nat.beq (Nat.mul r l) 1 = true) (hc : stop full k test c = true) :
    Checks full test (r*l) ∧ ∃ z, k z = true := by
  rw [stop, Bool.and_eq_true] at hc
  rw [show r*l = 1 from Nat.beq_eq.mp h]
  exact ⟨checks_one hc.1, c, hc.2⟩

theorem factors_spec {pc : Certify} (hp : PrimeSpec pc) (full : Bool)
    (k : TailCheck) (b : ℕ) : FactorSpec full k (factors pc full k b) := by
  induction b with
  | zero =>
    intro test r l c h
    change (Nat.beq (Nat.mul r l) 1 && stop full k test c) = true at h
    rw [Bool.and_eq_true] at h
    exact stop_spec h.1 h.2
  | succ b ih =>
    intro test r l c h
    change factorStep pc full k (factors pc full k b) test r l c = true at h
    rw [factorStep, Bool.cond_eq_ite] at h
    split at h
    · exact stop_spec (by assumption) h
    · exact proceed_spec hp ih h

end
end Zed12
end

section
namespace Zed12

noncomputable section

/-- Modular exponentiation in radix 64. The witnesses are small, so the
    powers of individual digits can be formed before the remainder. -/
def raiseMod (m x : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun e => Nat.mod (Nat.pow x e) m)
    (fun _ g e =>
      cond (Nat.ble e 63)
        (Nat.mod (Nat.pow x e) m)
        (Nat.mod (Nat.mul (Nat.pow (g (Nat.div e 64)) 64)
          (Nat.pow x (Nat.mod e 64))) m))

theorem raiseMod_eq (m x b e : ℕ) : raiseMod m x b e = x ^ e % m := by
  induction b generalizing e with
  | zero => rfl
  | succ b ih =>
    change (cond (e.ble 63) (x ^ e % m)
      (raiseMod m x b (e / 64) ^ 64 * x ^ (e % 64) % m)) = _
    rw [Bool.cond_eq_ite]
    split
    · rfl
    · rw [ih, ← Nat.mod_mul_mod, ← Nat.pow_mod, Nat.mod_mul_mod, ← pow_mul, ← pow_add,
        Nat.mul_comm (e / 64), Nat.add_comm (64 * _), Nat.mod_add_div]

def hasOrder (n x p : ℕ) : Bool :=
  Nat.beq (Nat.gcd (Nat.sub (raiseMod n x 22 (Nat.div (Nat.sub n 1) p)) 1) n) 1

theorem hasOrder_spec {n x p : ℕ} (h : hasOrder n x p = true) :
    Nat.gcd (x ^ ((n-1)/p) % n - 1) n = 1 := by
  rw [hasOrder, Nat.beq_eq, raiseMod_eq] at h
  exact h

end
end Zed12
end

section
namespace Zed12

end Zed12
end

section
namespace Zed12

open Zed08

/-- Transfer a coprimality check to a full interval of trial divisors. -/
def Covers (P k x : ℕ) : Prop := ∀ n, Nat.Coprime n P → Nat.Coprime n (intervalProduct k x)

theorem cover_single {P k x t : ℕ}
    (h : squaringRem (intervalProduct k x) P t % intervalProduct k x = 0) :
    Covers P k x := fun _ hn => smallCoverAux h hn

theorem cover_join {P k x : ℕ} (h : Covers P k x) (h' : Covers P k (x+2^k)) :
    Covers P (k+1) x := by
  intro n hn
  rw [intervalProduct]
  exact (h n hn).mul_right (h' n hn)

theorem attach {P k x k₂ y : ℕ} (h : Covers P k x) (h' : Covers P k y)
    (he : y = x + 2^k) (hk : k₂ = k+1) : Covers P k₂ x := by
  subst y
  subst k₂
  exact cover_join h h'

theorem primeByCover {P k n : ℕ} (hP : Covers P k 0) (hn : 2 ≤ n)
    (hx : n ≤ 2^k * 2^k) (h : Nat.beq (Nat.gcd n P) 1 = true) : Nat.Prime n :=
  gcdSmall_sound hn hx (beq_iff_eq.mpr
    (hP n (Nat.coprime_iff_gcd_eq_one.mpr (Nat.beq_eq.mp h))).gcd_eq_one)

theorem covers4 : Covers trial4 4 0 :=
  (cover_single cover4x0)

theorem covers6 : Covers bulk6 6 0 :=
  (cover_single cover6x0)

theorem covers10 : Covers bulk10 10 0 :=
  (cover_single cover10x0)

theorem covers16 : Covers bulk16 16 0 :=
  (cover_single cover16x0)

theorem covers17 : Covers bulk17 17 0 :=
  (@attach bulk17 16 0 17 65536
    (cover_single cover17x0)
    (cover_single cover17x1) rfl rfl)

theorem covers20 : Covers bulk20 20 0 :=
  (@attach bulk20 19 0 20 524288
    (@attach bulk20 18 0 19 262144
    (@attach bulk20 17 0 18 131072
    (@attach bulk20 16 0 17 65536
    (cover_single cover20x0)
    (cover_single cover20x1) rfl rfl)
    (@attach bulk20 16 131072 17 196608
    (cover_single cover20x2)
    (cover_single cover20x3) rfl rfl) rfl rfl)
    (@attach bulk20 17 262144 18 393216
    (@attach bulk20 16 262144 17 327680
    (cover_single cover20x4)
    (cover_single cover20x5) rfl rfl)
    (@attach bulk20 16 393216 17 458752
    (cover_single cover20x6)
    (cover_single cover20x7) rfl rfl) rfl rfl) rfl rfl)
    (@attach bulk20 18 524288 19 786432
    (@attach bulk20 17 524288 18 655360
    (@attach bulk20 16 524288 17 589824
    (cover_single cover20x8)
    (cover_single cover20x9) rfl rfl)
    (@attach bulk20 16 655360 17 720896
    (cover_single cover20x10)
    (cover_single cover20x11) rfl rfl) rfl rfl)
    (@attach bulk20 17 786432 18 917504
    (@attach bulk20 16 786432 17 851968
    (cover_single cover20x12)
    (cover_single cover20x13) rfl rfl)
    (@attach bulk20 16 917504 17 983040
    (cover_single cover20x14)
    (cover_single cover20x15) rfl rfl) rfl rfl) rfl rfl) rfl rfl)

def quick (n : ℕ) : Bool :=
  Bool.and (Nat.ble 2 n)
    (cond (Nat.ble n 16) (Nat.beq (Nat.gcd n (intervalProduct 2 0)) 1 || Nat.ble n 3)
      (cond (Nat.ble n 256) (Nat.beq (Nat.gcd n trial4) 1)
        (cond (Nat.ble n 4096) (Nat.beq (Nat.gcd n bulk6) 1)
          (cond (Nat.ble n 1048576) (Nat.beq (Nat.gcd n bulk10) 1)
            (Bool.and (Nat.ble n 1099511627776) (Nat.beq (Nat.gcd n bulk20) 1))))))

theorem quick_spec {n : ℕ} (h : quick n = true) : Nat.Prime n := by
  rw [quick, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨hn, h⟩ := h
  simp only [Bool.cond_eq_ite, Nat.ble_eq] at h
  split_ifs at h with h₁ h₂ h₃ h₄
  · rw [Bool.or_eq_true, Nat.ble_eq] at h
    rcases h with hg | ht
    · exact gcdSmall_sound (k := 2) hn h₁ hg
    · rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl
      · exact Nat.prime_two
      · exact Nat.prime_three
  · exact primeByCover covers4 hn h₂ h
  · exact primeByCover covers6 hn h₃ h
  · exact primeByCover covers10 hn h₄ h
  · rw [Bool.and_eq_true, Nat.ble_eq] at h
    exact primeByCover covers20 hn h.1 h.2

end Zed12
end

section
namespace Zed12

noncomputable section

def trySmall : Certify := fun n k c => Bool.and (quick n) (k c)

def tryOrder (pc : Certify) (n a r l : ℕ) (k : TailCheck) (c : ℕ) : Bool :=
  let m := Nat.mul r l
  let e := Nat.sub n 1
  Bool.and (Nat.beq (Nat.mod e m) 0)
    (Bool.and (Nat.ble n (Nat.mul m m))
      (Bool.and (Nat.beq (raiseMod n a 22 e) 1)
        (factors pc false k 36 (hasOrder n a) r l c)))

def tryBig (pc : Certify) : Certify := fun n k c =>
  let e := Nat.sub n 1
  let l := smallPart e
  let r := Nat.div e l
  tryOrder pc n (witness c) r (cond (Nat.ble n (Nat.mul r r)) 1 l) k (tailCode c)

def certify : ℕ → Certify :=
  Nat.rec (motive := fun _ => Certify)
    trySmall (fun _ pc n k c =>
      cond (Nat.ble n 1099511627776) (trySmall n k c) (tryBig pc n k c))

theorem trySmall_spec : PrimeSpec trySmall := by
  intro n k c h
  rw [trySmall, Bool.and_eq_true] at h
  exact ⟨quick_spec h.1, c, h.2⟩

theorem tryOrder_spec {pc : Certify} {n a r l c : ℕ} {k : TailCheck}
    (hp : PrimeSpec pc) (hn : 2 ≤ n) (h : tryOrder pc n a r l k c = true) :
    n.Prime ∧ ∃ z, k z = true := by
  simp only [tryOrder, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, raiseMod_eq] at h
  obtain ⟨hc, hk⟩ := factors_spec hp false k 36 _ _ _ _ h.2.2.2
  refine ⟨pocklington hn (Nat.dvd_of_mod_eq_zero h.1) h.2.1 h.2.2.1 ?_, hk⟩
  intro p hpp hd
  exact hasOrder_spec (hc.2 rfl p hpp hd)

theorem certify_spec (b : ℕ) : PrimeSpec (certify b) := by
  induction b with
  | zero => exact trySmall_spec
  | succ b ih =>
    intro n k c h
    change (cond (Nat.ble n 1099511627776) (trySmall n k c)
      (tryBig (certify b) n k c)) = true at h
    simp only [Bool.cond_eq_ite, Nat.ble_eq] at h
    split at h
    · exact trySmall_spec n k c h
    · unfold tryBig at h
      exact tryOrder_spec ih (by omega) h

/-- All divisors of f pass the test, and a suffix passes the continuation. -/
def allDivisors (f : ℕ) (test : ℕ → Bool) (k : TailCheck) (c : ℕ) : Bool :=
  let l := smallPart f
  let r := Nat.div f l
  Bool.and (Nat.beq (Nat.mul r l) f) (factors (certify 14) true k 36 test r l c)

theorem allDivisors_spec {f c : ℕ} {test : ℕ → Bool} {k : TailCheck}
    (h : allDivisors f test k c = true) :
    (∀ a, a ∣ f → test a = true) ∧ ∃ z, k z = true := by
  simp only [allDivisors, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨hc, hk⟩ := factors_spec (certify_spec 14) true k 36 _ _ _ _ h.2
  rw [show f.div (smallPart f) * smallPart f = f from h.1] at hc
  exact ⟨hc.1 rfl, hk⟩

end
end Zed12
end

section
namespace Zed12

/-- Algebraic data of the last two prime factors. -/
structure LastPair (d T F z w : ℕ) : Prop where
  pd : 0 < d
  pz : z.Prime
  pw : w.Prime
  zw : z < w
  gt : T < d*z
  eqn : F = (d*z - T) * (d*w - T)

namespace LastPair

variable {d T F z w : ℕ} (hp : LastPair d T F z w)
include hp

theorem gt' : T < d*w := hp.gt.trans (Nat.mul_lt_mul_of_pos_left hp.zw hp.pd)

theorem sq : (d*z - T) * (d*z - T) < F := by
  rw [hp.eqn]
  exact Nat.mul_lt_mul_of_pos_left
    (by have := Nat.mul_lt_mul_of_pos_left hp.zw hp.pd; have := hp.gt; omega)
    (Nat.sub_pos_of_lt hp.gt)

theorem dvd : d*z - T ∣ F := hp.eqn.symm ▸ dvd_mul_right _ _

theorem quotient : F / (d*z - T) = d*w - T := by
  rw [hp.eqn, Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hp.gt)]

theorem pos : 0 < F := lt_of_le_of_lt (Nat.zero_le _) hp.sq

end LastPair

/-- A proper common divisor gives a compositeness certificate. -/
def splitBy (m n : ℕ) : Bool :=
  let g := Nat.gcd m n
  Bool.and (Bool.not (Nat.beq g 1)) (Bool.not (Nat.beq g n))

theorem splitBy_false {p : ℕ} (hp : p.Prime) (m : ℕ) : splitBy m p = false := by
  unfold splitBy
  dsimp only
  rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right m p) with he | he
  · simp only [he, Nat.beq_refl, Bool.not_true, Bool.false_and]
  · simp only [he, Nat.beq_refl, Bool.not_true, Bool.and_false]

def composite (n : ℕ) : Bool :=
  splitBy bulk20 n || splitBy bulk6 n || splitBy bulk10 n ||
    splitBy bulk16 n || splitBy bulk17 n

theorem not_composite {p : ℕ} (hp : p.Prime) : composite p = false := by
  simp only [composite,splitBy_false hp,Bool.false_or]

def pass (d T F y a : ℕ) : Bool :=
  Bool.or (Bool.not (Nat.beq (Nat.mod (Nat.add T a) d) 0))
    (Bool.or (Nat.ble F (Nat.mul a a))
      (let b := Nat.div F a
       let z := Nat.div (Nat.add T a) d
       Bool.or (Bool.not (Nat.beq (Nat.mod (Nat.add T b) d) 0))
        (Bool.or (Nat.ble z y)
          (Bool.or (composite z) (composite (Nat.div (Nat.add T b) d))))))

theorem pass_false {d T F y z w : ℕ} (h : LastPair d T F z w) (hy : y < z) :
    pass d T F y (d*z - T) = false := by
  have he : Nat.ble F ((d*z - T)*(d*z - T)) = false :=
    Bool.eq_false_iff.mpr (fun hc => h.sq.not_ge (Nat.ble_eq.mp hc))
  have hz : Nat.ble z y = false :=
    Bool.eq_false_iff.mpr (fun hc => hy.not_ge (Nat.ble_eq.mp hc))
  change (!Nat.beq ((T+(d*z-T)) % d) 0 ||
    (Nat.ble F ((d*z-T)*(d*z-T)) ||
      (!Nat.beq ((T+F/(d*z-T)) % d) 0 ||
        (Nat.ble ((T+(d*z-T))/d) y ||
          (composite ((T+(d*z-T))/d) || composite ((T+F/(d*z-T))/d)))))) = _
  rw [he, h.quotient, Nat.add_sub_of_le h.gt.le, Nat.add_sub_of_le h.gt'.le,
    Nat.mul_div_cancel_left _ h.pd, Nat.mul_div_cancel_left _ h.pd, hz,
    not_composite h.pz, not_composite h.pw, Nat.mul_mod_right, Nat.mul_mod_right]
  rfl

noncomputable def noPair (d T F y : ℕ) : TailCheck → ℕ → Bool :=
  allDivisors F (pass d T F y)

theorem noPair_spec {d T F y c : ℕ} {k : TailCheck} (h : noPair d T F y k c = true) :
    (∀ z w, y < z → ¬LastPair d T F z w) ∧ ∃ u, k u = true := by
  obtain ⟨hc, h'⟩ := allDivisors_spec h
  refine ⟨?_, h'⟩
  intro z w hz hp
  have hg := hc _ hp.dvd
  rw [pass_false hp hz] at hg
  contradiction

end Zed12
end

section
namespace Zed12

open Zed08

theorem coprimeInterval {p k x : ℕ} (hp : p.Prime)
    (h : x + 2^k < p) : p.Coprime (intervalProduct k x) := by
  induction k generalizing x with
  | zero =>
    rw [intervalProduct, hp.coprime_iff_not_dvd]
    rw [pow_zero] at h
    exact fun hd => h.not_ge (Nat.le_of_dvd (by omega) hd)
  | succ k ih =>
    rw [intervalProduct, Nat.coprime_mul_iff_right]
    rw [pow_succ] at h
    exact ⟨ih (by omega), ih (by omega)⟩

theorem inProduct {p k M : ℕ} (hp : p.Prime) (h : 2^k < p)
    (hc : intervalProduct k 0 % M = 0) : Nat.gcd p M = 1 :=
  ((coprimeInterval (k := k) (x := 0) hp (by omega)).of_dvd_right
    (Nat.dvd_of_mod_eq_zero hc)).gcd_eq_one

set_option maxHeartbeats 40000000 in
theorem divides17 : intervalProduct 17 0 % bulk17 = 0 := by decide +kernel

set_option maxHeartbeats 40000000 in
theorem divides16 : intervalProduct 16 0 % bulk16 = 0 := by decide +kernel

theorem divides10 : intervalProduct 10 0 % bulk10 = 0 := by decide +kernel

theorem prime_gcd17 {p : ℕ} (hp : p.Prime) (h : 131072 < p) : p.gcd bulk17 = 1 :=
  inProduct hp h divides17

theorem prime_gcd16 {p : ℕ} (hp : p.Prime) (h : 65536 < p) : p.gcd bulk16 = 1 :=
  inProduct hp h divides16

theorem prime_gcd10 {p : ℕ} (hp : p.Prime) (h : 1024 < p) : p.gcd bulk10 = 1 :=
  inProduct hp h divides10

end Zed12
end

section
namespace Zed12

noncomputable section

abbrev StreamTest := TailCheck → ℕ → Bool

def done : StreamTest := fun k c => k c

def thenCheck (u v : StreamTest) : StreamTest := fun k => u (v k)

def withCode (u : StreamTest) (c : ℕ) : Bool := u (fun z => Nat.beq z 0) c

def TestSpec (u : StreamTest) (P : Prop) : Prop :=
  ∀ k c, u k c = true → P ∧ ∃ z, k z = true

theorem testResult {u : StreamTest} {P : Prop} {c : ℕ} (hu : TestSpec u P)
    (h : withCode u c = true) : P := (hu _ _ h).1

theorem then_spec {u v : StreamTest} {P Q : Prop} (hu : TestSpec u P)
    (hv : TestSpec v Q) : TestSpec (thenCheck u v) (P ∧ Q) := by
  intro k c h
  obtain ⟨hp, z, hz⟩ := hu (v k) c h
  obtain ⟨hq, hr⟩ := hv k z hz
  exact ⟨⟨hp, hq⟩, hr⟩

def traverse (f : ℕ → StreamTest) (len : ℕ) : ℕ → ℕ → StreamTest :=
  Nat.rec (motive := fun _ => ℕ → StreamTest) f (fun b g x =>
    thenCheck (g x) (g (Nat.add x (Nat.shiftLeft len b))))

theorem traverse_spec {f : ℕ → StreamTest} {len : ℕ} {P : ℕ → Prop}
    (hf : ∀ x, TestSpec (f x) (P x)) (b x : ℕ) :
    TestSpec (traverse f len b x)
      (∀ i, i < 2^b → P (x + len*i)) := by
  induction b generalizing x with
  | zero =>
    intro k c h
    obtain ⟨h₁,h₂⟩ := hf x k c h
    refine ⟨?_,h₂⟩
    intro i hi
    rw [pow_zero] at hi
    simpa only [show i = 0 by omega, mul_zero, add_zero] using h₁
  | succ b ih =>
    intro k c h
    obtain ⟨⟨h₁,h₂⟩,hc⟩ := then_spec (ih x) (ih (Nat.add x (Nat.shiftLeft len b))) k c h
    refine ⟨?_, hc⟩
    intro i hi
    by_cases hh : i < 2^b
    · exact h₁ _ hh
    · rw [pow_succ] at hi
      have he := h₂ (i-2^b) (by omega)
      change P (x + (len <<< b) + len*(i-2^b)) at he
      rw [Nat.shiftLeft_eq, Nat.add_assoc, ← Nat.left_distrib, Nat.add_sub_of_le (by omega)] at he
      exact he

def six (f : ℕ → StreamTest) (x : ℕ) : StreamTest :=
  thenCheck (thenCheck (f (Nat.add x 7)) (f (Nat.add x 13)))
   (thenCheck (thenCheck (f (Nat.add x 17)) (f (Nat.add x 19)))
              (thenCheck (f (Nat.add x 23)) (f (Nat.add x 29))))

def Six (P : ℕ → Prop) (x : ℕ) : Prop :=
  (P (x+7) ∧ P (x+13)) ∧ (P (x+17) ∧ P (x+19)) ∧ P (x+23) ∧ P (x+29)

theorem six_spec {f : ℕ → StreamTest} {P : ℕ → Prop}
    (h : ∀ y, TestSpec (f y) (P y)) (x : ℕ) :
    TestSpec (six f x) (Six P x) :=
  then_spec (then_spec (h _) (h _)) (then_spec (then_spec (h _) (h _)) (then_spec (h _) (h _)))

def checkY (a b q A C y : ℕ) : StreamTest :=
  let P := Nat.mul A y
  let T := Nat.mul C (Nat.sub y 1)
  let d := Nat.sub T P
  let F := Nat.sub (Nat.mul P T) (Nat.mul 3 d)
  cond (Bool.or (Nat.beq d 0)
    (Bool.or (Nat.beq (Nat.mod y a) 1)
      (Bool.or (Nat.beq (Nat.mod y b) 1)
        (Bool.or (Nat.beq (Nat.mod y q) 1)
          (Bool.not (Nat.beq (Nat.gcd y bulk17) 1))))))
    done (noPair d T F y)

def deep (a b q A C depth x c : ℕ) : Bool :=
  withCode (traverse (six (checkY a b q A C)) 30 depth x) c

def fermat (depth x c : ℕ) : Bool :=
  deep 17 257 65537 4294967295 4294967296 depth x c

end
end Zed12
end

section
namespace Zed12

def Eligible (a b q y : ℕ) : Prop :=
  131072 < y ∧ Nat.Prime y ∧ y % 5 ≠ 1 ∧ y % a ≠ 1 ∧ y % b ≠ 1 ∧ y % q ≠ 1

def ClearY (A C y : ℕ) : Prop :=
  let P := A*y
  let T := C*(y-1)
  let d := T-P
  ∀ z w, y < z → ¬LastPair d T (P*T-3*d) z w

def ClearBlock (a b q A C x h : ℕ) : Prop :=
  ∀ y, x ≤ y → y < h → Eligible a b q y → ClearY A C y

theorem checkY_spec (a b q A C y : ℕ) :
    TestSpec (checkY a b q A C y) (Eligible a b q y → ClearY A C y) := by
  intro k c h
  rw [checkY] at h
  simp only [Bool.cond_eq_ite] at h
  split at h
  · rename_i ho
    refine ⟨?_, c, h⟩
    rintro ⟨h₁,hp,_,ha,hb,hq⟩ z w _ ht
    have hd := ht.pd
    have hg := prime_gcd17 hp h₁
    simp only [Bool.or_eq_true, Nat.beq_eq, hg, Nat.beq_refl, Bool.not_true,
      Bool.false_eq_true, or_false] at ho
    rcases ho with he | he | he | he
    · exact hd.ne' he
    · exact ha he
    · exact hb he
    · exact hq he
  · obtain ⟨h₁,h₂⟩ := noPair_spec h
    exact ⟨fun _ => h₁,h₂⟩

theorem prime_remainder {y : ℕ} (hy : y.Prime) (p : ℕ) (h : 1 < p) (h' : p < y) :
    y % p ≠ 0 :=
  fun hc => (Nat.prime_def_lt'.mp hy).2 _ h h' (Nat.dvd_of_mod_eq_zero hc)

theorem six_residue (r : ℕ) (h : r < 30) (h₂ : r % 2 ≠ 0) (h₃ : r % 3 ≠ 0)
    (h₅ : r % 5 ≠ 0) (h₁ : r % 5 ≠ 1) :
    r = 7 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 29 := by
  interval_cases r <;> omega

theorem apply_six {P : ℕ → Prop} {x b y : ℕ}
    (h : ∀ i, i < 2^b → Six P (x+30*i))
    (hx : x % 30 = 0) (hlo : x ≤ y) (hhi : y < x+30*2^b)
    (hy : y.Prime) (hm : 5 < y) (h5 : y % 5 ≠ 1) : P y := by
  let i := (y-x)/30
  have hi : i < 2^b := by unfold i; omega
  have hr : x + 30*i ≤ y ∧ y < x + 30*i + 30 := by unfold i; omega
  have h2 := prime_remainder hy 2 (by decide) (by omega)
  have h3 := prime_remainder hy 3 (by decide) (by omega)
  have h0 := prime_remainder hy 5 (by decide) hm
  have hu := six_residue (y % 30) (Nat.mod_lt _ (by decide))
    (by rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 30)])
    (by rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 30)])
    (by rwa [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 30)])
    (by rwa [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 30)])
  have he : y = x + 30*i + y % 30 := by omega
  obtain ⟨⟨a,b'⟩,⟨c,d⟩,e,f⟩ := h i hi
  rw [he]
  rcases hu with h'|h'|h'|h'|h'|h' <;> rw [h'] <;> assumption

theorem deep_spec {a b q A C depth x c : ℕ} (hx : x % 30 = 0)
    (h : deep a b q A C depth x c = true) :
    ClearBlock a b q A C x (x+30*2^depth) := by
  have ht := testResult (traverse_spec (len := 30)
    (six_spec (checkY_spec a b q A C)) depth x) h
  intro y hl hh hy
  exact (apply_six ht hx hl hh hy.2.1 (by have := hy.1; omega) hy.2.2.1) hy

theorem clear_join {a b q A C l m r : ℕ}
    (hl : ClearBlock a b q A C l m) (hr : ClearBlock a b q A C m r) :
    ClearBlock a b q A C l r := by
  intro y h₁ h₂
  rcases lt_or_ge y m with hy|hy
  · exact hl y h₁ hy
  · exact hr y hy h₂

end Zed12
end

section
namespace Zed12

/-- An ordered list of the remaining primes, with product P and twice
    the totient T of the primes that have already been fixed. -/
structure Node (P T m r : ℕ) (l : List ℕ) : Prop where
  odd : Odd P
  even : Even T
  size : 4 ≤ T
  sep : P < T
  last : 3 ≤ m
  tail : Zed12.Initial.tailOK P T m r l

structure Next (P T m r x : ℕ) : Prop where
  prime : Nat.Prime x
  odd : Odd x
  grow : m < x
  lo : T < (T-P)*x
  hi : (T-P)*x < r*T
  gcd : Nat.gcd P (x-1) ∣ 3

namespace Node

theorem step {P T m r x : ℕ} {xs : List ℕ} (h : Node P T m (r+2) (x::xs)) :
    Next P T m (r+2) x ∧ Node (P*x) (T*(x-1)) x (r+1) xs := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ :=
    Zed12.Initial.step_bounds h.odd h.even h.size h.sep h.last h.tail
  obtain ⟨hp,ho,hx⟩ := h.tail.2.1 x List.mem_cons_self
  have hm := h.last
  have hd : 0 < T-P := Nat.sub_pos_of_lt h.sep
  have ht := h.size
  have hlo := (Nat.div_lt_iff_lt_mul hd).mp (show T/(T-P) < x by omega)
  have hhi := (Nat.le_div_iff_mul_le hd).mp (show x ≤ ((r+2)*T-1)/(T-P) by omega)
  have h0 : 0 < (r+2)*T := Nat.mul_pos (by omega) (by omega)
  rw [Nat.mul_comm x] at hlo hhi
  exact ⟨⟨hp, ho, hx, hlo, by omega, Nat.dvd_of_mod_eq_zero h₄⟩,
    h.odd.mul ho, h.even.mul_right _,
    ht.trans (Nat.le_mul_of_pos_right T (by omega)), h₃, by omega, h₅⟩

theorem pair {P T m z w : ℕ} (h : Node P T m 2 [z,w]) :
    LastPair (T-P) T (P*T-3*(T-P)) z w := by
  obtain ⟨hz,hu⟩ := h.step
  obtain ⟨hw,_,hzw⟩ := hu.tail.2.1 w List.mem_cons_self
  have he := h.tail.2.2.2
  simp only [List.prod_cons, List.prod_nil, Zed08.mProd_cons, show Zed08.mProd [] = 1 by rfl, mul_one] at he
  change P*(z*w) = T*((z-1)*(w-1)) + 3 at he
  refine ⟨Nat.sub_pos_of_lt h.sep, hz.prime, hw, hzw, hz.lo, ?_⟩
  rw [Nat.mul_comm 3]
  exact (Zed08.pairProduct h.sep hz.lo hz.prime hw hzw he).symm

end Node

theorem Next.avoid {P T m r x p : ℕ} (s : Next P T m r x)
    (hp : p ∣ P) (hb : 3 < p) : x % p ≠ 1 := by
  intro he
  have hd : p ∣ x-1 :=
    (Nat.modEq_iff_dvd' (s.prime.one_lt.le)).mp
      (show 1 % p = x % p by rw [Nat.mod_eq_of_lt (by omega : 1 < p), he])
  exact hb.not_ge (Nat.le_of_dvd (by decide) ((Nat.dvd_gcd hp hd).trans s.gcd))

def A4 (a b : ℕ) := 15*a*b
def C4 (a b : ℕ) := 16*(a-1)*(b-1)
def A5 (a b q : ℕ) := A4 a b * q
def C5 (a b q : ℕ) := C4 a b * (q-1)

structure Frame (a b q y z w : ℕ) : Prop where
  permit : Zed12.Initial.permitted 5 a b
  fst : Next 15 16 5 6 a
  snd : Next (15*a) (16*(a-1)) a 5 b
  fifth : Next (A4 a b) (C4 a b) b 4 q
  sixth : Next (A5 a b q) (C5 a b q) q 3 y
  pre : Node (A5 a b q) (C5 a b q) q 3 [y,z,w]
  pair : Node (A5 a b q * y) (C5 a b q * (y-1)) y 2 [z,w]
  bound : tight (A5 a b q * y * z * w)

theorem reduce_frame (h : ∀ a b q y z w, ¬Frame a b q y z w) : Remaining := by
  intro a b q y z w hp ht hb
  have h₀ : Node 3 4 3 7 [5,a,b,q,y,z,w] :=
    ⟨by decide, by decide, le_rfl, by decide, le_rfl, ht⟩
  have h₁ : Node 15 16 5 6 [a,b,q,y,z,w] := h₀.step.2
  obtain ⟨ha,h₂⟩ := h₁.step
  obtain ⟨hd,h₃⟩ := h₂.step
  obtain ⟨hq,h₄⟩ := h₃.step
  obtain ⟨hy,h₅⟩ := h₄.step
  refine h a b q y z w ⟨hp, ha, hd, hq, hy, h₄, h₅, ?_⟩
  simpa only [List.prod_cons, List.prod_nil, mul_one, A5, A4, ← Nat.mul_assoc,
    show 3*5 = 15 by decide] using hb

end Zed12
end

section
namespace Zed12

def gap (A C y : ℕ) := C*(y-1) - A*y

def target (A C y : ℕ) := A*y*(C*(y-1)) - 3*gap A C y

namespace Frame

variable {a b q y z w : ℕ} (h : Frame a b q y z w)
include h

theorem fifth_large : 3 < q :=
  lt_trans (by have := h.fst.grow; have := h.snd.grow; omega) h.fifth.grow

theorem yz : y < z := (h.pair.tail.2.1 z List.mem_cons_self).2.2

theorem lastPair :
    LastPair (gap (A5 a b q) (C5 a b q) y) (C5 a b q * (y-1))
      (target (A5 a b q) (C5 a b q) y) z w := h.pair.pair

theorem zw : z < w := h.lastPair.zw

theorem eligible (hy : 131072 < y) : Eligible a b q y := by
  have ha := h.fst.grow
  have hb := h.snd.grow
  refine ⟨hy, h.sixth.prime, h.sixth.avoid ?_ (by decide),
    h.sixth.avoid ?_ (by omega), h.sixth.avoid ?_ (by omega),
    h.sixth.avoid (dvd_mul_left _ _) h.fifth_large⟩
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (by decide : 5 ∣ 15) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem avoidsQ :
    q % 5 ≠ 1 ∧ q % a ≠ 1 ∧ q % b ≠ 1 := by
  have ha := h.fst.grow
  have hb := h.snd.grow
  exact ⟨h.fifth.avoid (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (by decide : 5 ∣ 15) _) _) (by decide),
    h.fifth.avoid (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (by omega),
    h.fifth.avoid (dvd_mul_left _ _) (by omega)⟩

theorem outside {l r : ℕ} (hf : ClearBlock a b q (A5 a b q) (C5 a b q) l r)
    (hy : 131072 < y) (hl : l ≤ y) : r ≤ y :=
  le_of_not_gt (fun hr => hf y hl hr (h.eligible hy) z w h.yz h.lastPair)

theorem gap_formula :
    gap (A5 a b q) (C5 a b q) y + C5 a b q = (C5 a b q-A5 a b q)*y := by
  have hu := h.pair.sep
  unfold gap
  rw [Nat.sub_mul, Nat.mul_sub_one] at *
  omega

theorem gap_lt : gap (A5 a b q) (C5 a b q) y < 2*C5 a b q := by
  have hh := h.sixth.hi
  have := h.gap_formula
  omega

theorem below : (A5 a b q)*y < C5 a b q*(y-1) := h.pair.sep

theorem sum :
    C5 a b q*(y-1)*(z+w) =
      gap (A5 a b q) (C5 a b q) y * (z*w) + C5 a b q*(y-1) + 3 := by
  have he := h.pair.tail.2.2.2
  simp only [List.prod_cons, List.prod_nil, Zed08.mProd_cons, show Zed08.mProd [] = 1 by rfl,
    mul_one, ← Nat.mul_assoc] at he
  exact Zed12.Initial.pair_sum h.below h.lastPair.pz.one_lt h.lastPair.pw.one_lt he

end Frame
end Zed12
end

namespace Zed12.Roll

def c257_117203 : ℕ := 0x4928f2be001a301000650e37f0000000000149418004eda17f56a97ab4001347b0004aa597f0000000000121ae8004476b7f4928f2be001a309000651017e0000000000149470004edb57e56a97ab4001347f8004aa6b7e0000000000121b3000447797e4928f2be001a31b000651457d0000000000149538004ede37d56a97ab4001348b0004aa977d0000000000121bd0004479d7d4928f2be001a337000651b17c0000000000149670004ee2b7c56a97ab4001349c8004aad97c0000000000121cd000447d77c4928f2be001a341800651d77b00000000001496e0004ee477b56a97ab400134a30004aaf17b0000000000121d2800447eb7b4928f2be001a34e800652097a0000000000149770004ee677a56a97ab400134ab0004ab0f7a0000000000121d9800448057a4928f2be001a356000652257900000000001497c8004ee7b7956a97ab400134af8004ab21790000000000121de00044815794928f2be001a35e00065243780000000000149820004ee8f7856a97ab400134b48004ab33780000000000121e200044825784928f2be001a3680006526b770000000000149890004eea97756a97ab400134bb0004ab4b770000000000121e800044839774928f2be001a377800652a5760000000000149938004eed17656a97ab400134c48004ab6f760000000000121f080044857764928f2be001a384800652d57500000000001499c8004eef37556a97ab400134cc8004ab8d750000000000121f780044871754928f2be001a39c0006532f740000000000149ac8004ef2f7456a97ab400134db0004abc574000000000012204800448a1744928f2be001a39e80065337730000000000149ae8004ef357356a97ab400134dc8004abcb73000000000012206000448a5734928f2be001a3a38006534b720000000000149b20004ef437256a97ab400134df8004abd772000000000012209000448af724928f2be001a3e400065441710000000000149de8004efe97156a97ab400135078004ac6d7100000000001222d00044931714928f2be001a3f90006548f700000000000149ed0004f01f7056a97ab400135148004ac9f700000000000122388004495b704928f2be001a410000654e76f0000000000149fd0004f05b6f56a97ab400135230004acd56f000000000012245000449896f4928f2be001a42a0006554b6e000000000014a0f0004f09d6e56a97ab400135330004ad116e000000000012253800449bd6e4928f2be001a4370006557b6d000000000014a180004f0bf6d56a97ab4001353b0004ad316d00000000001225b000449d76d4928f2be001a451000655dd6c000000000014a2a0004f1016c56a97ab4001354b0004ad6d6c00000000001226900044a0b6c4928f2be001a45e0006560f6b000000000014a330004f1236b56a97ab400135530004ad8b6b00000000001227080044a256b4928f2be001a478000656716a000000000014a450004f1656a56a97ab400135638004adc96a00000000001227f00044a596a4928f2be001a47f8006568f69000000000014a4a0004f1796956a97ab400135680004addb6900000000001228300044a69694928f2be001a4ac0006573768000000000014a688004f1eb6856a97ab400135838004ae436800000000001229b80044ac1684928f2be001a4cd800657b767000000000014a800004f2436756a97ab400135988004ae91670000000000122ae80044b05674928f2be001a4e28006580766000000000014a8e8004f2776656a97ab400135a58004aec3660000000000122ba00044b2f664928f2be001a4f48006584b65000000000014a9b0004f2a76556a97ab400135b08004aeed650000000000122c400044b53654928f2be001a51b800658e164000000000014ab60004f30b6456a97ab400135c90004af49640000000000122da00044ba3644928f2be001a523800658fd63000000000014abb8004f31f6356a97ab400135ce0004af5b630000000000122de80044bb1634928f2be001a53b0006595762000000000014acc0004f35d6256a97ab400135dc8004af91620000000000122eb80044be1624928f2be001a5480006598961000000000014ad50004f37d6156a97ab400135e48004afb1610000000000122f280044bfb614928f2be001a57200065a2760000000000014af18004f3e96056a97ab400135fe8004b0136000000000001230a00044c4f604928f2be001a57f00065a595f000000000014afb0004f40b5f56a97ab400136068004b0315f00000000001231100044c695f4928f2be001a5b880065b335e000000000014b228004f49f5e56a97ab4001362a0004b0b95e00000000001233100044cdd5e4928f2be001a5c080065b515d000000000014b280004f4b35d56a97ab4001362f0004b0cb5d00000000001233580044ced5d4928f2be001a5c580065b655c000000000014b2b8004f4c15c56a97ab400136328004b0d75c00000000001233880044cf75c4928f2be001a5d800065bab5b000000000014b388004f4f15b56a97ab4001363d8004b1015b00000000001234280044d1b5b4928f2be001a5e500065bdd5a000000000014b418004f5135a56a97ab400136460004b1215a00000000001234a00044d355a4928f2be001a61c00065cad59000000000014b678004f5a15956a97ab400136680004b1a15900000000001236880044da5594928f2be001a63400065d0758000000000014b780004f5dd5856a97ab400136768004b1d95800000000001237580044dd3584928f2be001a63680065d1157000000000014b798004f5e35756a97ab400136788004b1df5700000000001237700044dd9574928f2be001a64e00065d6b56000000000014b8a0004f6215656a97ab400136870004b2175600000000001238400044e09564928f2be001a65b80065d9d55000000000014b930004f6435556a97ab4001368f0004b2355500000000001238b80044e23554928f2be001a66300065dbb54000000000014b988004f6575456a97ab400136940004b2495400000000001239000044e33544928f2be001a66b00065dd953000000000014b9e0004f66b5356a97ab400136990004b25b5300000000001239400044e43534928f2be001a67580065e0152000000000014ba58004f6875256a97ab4001369f8004b2735200000000001239a00044e57524928f2be001a69d00065e9751000000000014bc08004f6ed5156a97ab400136b80004b2d1510000000000123b000044ea7514928f2be001a6ad00065ed350000000000014bcb8004f7155056a97ab400136c18004b2f5500000000000123b900044ec7504928f2be001a6cc80065f4b4f000000000014be18004f7674f56a97ab400136d58004b33f4f0000000000123ca80044f054f4928f2be001a6d980065f7d4e000000000014bea8004f7894e56a97ab400136dd8004b35f4e0000000000123d180044f214e4928f2be001a6f980065ff54d000000000014c008004f7db4d56a97ab400136f10004b3a94d0000000000123e380044f5f4d4928f2be001a71b800660774c000000000014c180004f8334c56a97ab400137068004b3f94c0000000000123f680044fa54c4928f2be001a7438006610f4b000000000014c338004f8994b56a97ab4001371f0004b4574b00000000001240c80044ff54b4928f2be001a750800661414a000000000014c3d0004f8bb4a56a97ab400137278004b4754a0000000000124140004500f4a4928f2be001a78b0006621f49000000000014c650004f9514956a97ab4001374b8004b4fd4900000000001243400045083494928f2be001a7980006625148000000000014c6e8004f9734856a97ab400137538004b51d4800000000001243b8004509f484928f2be001a79b0006625b47000000000014c700004f9794756a97ab400137558004b5234700000000001243d000450a3474928f2be001a7b2800662b546000000000014c808004f9b74656a97ab400137640004b55b4600000000001244a800450d3464928f2be001a7d00006632545000000000014c950004fa034556a97ab400137760004b59f4500000000001245a8004510d454928f2be001a7f00006639d44000000000014cab0004fa554456a97ab4001378a0004b5eb4400000000001246c0004514d444928f2be001a7f8000663bb43000000000014cb08004fa694356a97ab4001378f0004b5fd430000000000124708004515d434928f2be001a80f8006641742000000000014cc10004faa74256a97ab4001379e0004b6354200000000001247e0004518d424928f2be001a81f8006645341000000000014ccc0004fad14156a97ab400137a78004b65b41000000000012487000451ad414928f2be001a82a8006647b40000000000014cd38004faeb4056a97ab400137ae8004b6734000000000001248d000451c3404928f2be001a83a800664b93f000000000014cde8004fb153f56a97ab400137b80004b6993f000000000012495800451e33f4928f2be001a85a800665313e000000000014cf48004fb673e56a97ab400137cc0004b6e53e0000000000124a7800452233e4928f2be001a85f800665453d000000000014cf80004fb753d56a97ab400137cf8004b6f13d0000000000124aa8004522d3d4928f2be001a867800665653c000000000014cfe0004fb893c56a97ab400137d48004b7033c0000000000124af0004523d3c4928f2be001a8a2800666433b000000000014d268004fc213b56a97ab400137f88004b78d3b0000000000124cf800452b33b4928f2be001a8aa800666613a000000000014d2c0004fc353a56a97ab400137fd8004b79f3a0000000000124d4000452c33a4928f2be001a8af8006667539000000000014d2f8004fc433956a97ab400138010004b7ad390000000000124d7000452cf394928f2be001a8b28006667f38000000000014d318004fc4b3856a97ab400138028004b7b3380000000000124d8800452d3384928f2be001a8d2800666f937000000000014d478004fc9d3756a97ab400138168004b7fd370000000000124ea00045315374928f2be001a8e80006674b36000000000014d568004fcd33656a97ab400138240004b82f360000000000124f60004533f364928f2be001a902800667b135000000000014d690004fd193556a97ab400138348004b86f3500000000001250500045375354928f2be001a908000667c534000000000014d6c8004fd273456a97ab400138380004b87b340000000000125080004537f344928f2be001a943000668a533000000000014d958004fdbf3356a97ab4001385c8004b90533000000000012528800453f5334928f2be001a94b000668c332000000000014d9b0004fdd33256a97ab400138618004b9193200000000001252d00045405324928f2be001a953000668e131000000000014da08004fde73156a97ab400138668004b92b3100000000001253180045415314928f2be001a958800668f730000000000014da48004fdf53056a97ab400138698004b9373000000000001253480045421304928f2be001a993800669d72f000000000014dcd0004fe8d2f56a97ab4001388e8004b9c32f000000000012555800454972f4928f2be001a9a100066a092e000000000014dd68004feb12e56a97ab400138968004b9e12e00000000001255d000454b32e4928f2be001a9a380066a132d000000000014dd88004feb72d56a97ab400138988004b9e92d00000000001255e800454b72d4928f2be001a9a900066a292c000000000014ddc0004fec52c56a97ab4001389b8004b9f52c000000000012561800454c32c4928f2be001a9d180066ac12b000000000014df80004ff2d2b56a97ab400138b48004ba532b000000000012578000455132b4928f2be001a9d980066ae12a000000000014dfd8004ff432a56a97ab400138b98004ba672a00000000001257c800455232a4928f2be001a9f180066b3d29000000000014e0e8004ff812956a97ab400138c88004ba9f2900000000001258980045553294928f2be001a9f480066b4728000000000014e100004ff872856a97ab400138ca8004baa52800000000001258b00045559284928f2be001aa1d00066bdf27000000000014e2c0004ffef2756a97ab400138e38004bb05270000000000125a1800455ab274928f2be001aa3500066c3d26000000000014e3d0005002f2656a97ab400138f28004bb3d260000000000125af000455db264928f2be001aa5d80066cd725000000000014e59000500972556a97ab4001390b8004bb9d250000000000125c58004562d254928f2be001aa7300066d2924000000000014e68000500cf2456a97ab400139190004bbcf240000000000125d180045657244928f2be001aa8600066d6f23000000000014e75000500ff2356a97ab400139250004bbfb230000000000125dc0004567d234928f2be001aa8e80066d8f22000000000014e7a800501132256a97ab4001392a0004bc0f220000000000125e08004568d224928f2be001aa9380066da321000000000014e7e800501212156a97ab4001392d0004bc1b210000000000125e400045699214928f2be001aabf00066e4720000000000014e9c800501912056a97ab400139480004bc81200000000000125fc000456ef204928c2be001a71c000650831f000000000014eb880051a5d1f54d97ab400139618004c5011f000000000012612800457411f4928c2be001a721000650971e000000000014ebc00051a6d1e54d97ab400139648004c50f1e0000000000126158004574b1e4928c2be001a734000650dd1d000000000014ec980051a9f1d54d97ab400139708004c53b1d000000000012620000457731d4928c2be001a744000651191c000000000014ed480051ac91c54d97ab4001397a8004c5611c000000000012629000457931c4928c2be001a769800651a71b000000000014eef00051b2f1b54d97ab400139920004c5bb1b00000000001263e000457df1b4928c2be001a7848006520b1a000000000014f0180051b771a54d97ab400139a30004c5fd1a00000000001264d800458151a4928c2be001a78c8006522919000000000014f0780051b8d1954d97ab400139a80004c60f1900000000001265200045825194928c2be001a7a20006527918000000000014f1680051bc71854d97ab400139b58004c6431800000000001265e00045851184928c2be001a7b5000652bf17000000000014f2380051bf91754d97ab400139c18004c6711700000000001266880045877174928c2be001a7c2000652f316000000000014f2d00051c1d1654d97ab400139ca0004c6911600000000001267000045893164928c2be001a80d8006540d15000000000014f6180051ce91554d97ab400139f90004c7471500000000001269a8004592b154928c2be001a82e0006548514000000000014f7880051d3f1454d97ab40013a0d8004c793140000000000126ac8004596d144928c2be001a85e8006553b13000000000014f9a80051dc31354d97ab40013a2c0004c809130000000000126c8000459d1134928c2be001a887000655d312000000000014fb700051e2f1254d97ab40013a458004c869120000000000126df00045a23124928c2be001a8d80006570311000000000014fef80051f0b1154d97ab40013a788004c92d1100000000001270c80045ac7114928c2be001a8dd8006571710000000000014ff380051f191054d97ab40013a7c0004c9391000000000001270f80045ad3104928c2be001a8fe000657910f00000000001500a80051f710f54d97ab40013a908004c9890f00000000001272200045b150f4928c2be001a9010006579b0e00000000001500c00051f770e54d97ab40013a920004c98f0e00000000001272380045b1b0e4928c2be001a927000658290d00000000001502700051fdd0d54d97ab40013aaa0004c9e90d00000000001273900045b670d4928c2be001a929800658330c00000000001502880051fe50c54d97ab40013aab8004c9f10c00000000001273a80045b6d0c4928c2be001a9420006588f0b00000000001503a000520270b54d97ab40013abb0004ca2b0b00000000001274800045b9f0b4928c2be001a94a000658ad0a00000000001503f8005203d0a54d97ab40013ac00004ca3f0a00000000001274c80045baf0a4928c2be001a952800658cb09000000000015045000520530954d97ab40013ac50004ca530900000000001275100045bbf094928c2be001a973000659450800000000001505c000520ab0854d97ab40013ad98004caa10800000000001276380045c01084928c2be001a988800659970700000000001506b800520e50754d97ab40013ae78004cad50700000000001277000045c2d074928c2be001a99c000659df06000000000015078800521190654d97ab40013af38004cb030600000000001277a80045c55064928c2be001a9a4000659fd0500000000001507e8005212f0554d97ab40013af88004cb170500000000001277f00045c65054928c2be001a9bc80065a590400000000001508f800521710454d97ab40013b080004cb510400000000001278d00045c97044928c2be001a9d280065aab0300000000001509f000521ab0354d97ab40013b158004cb850300000000001279900045cc3034928c2be001a9da80065ac9020000000000150a4800521c10254d97ab40013b1a8004cb990200000000001279e00045cd3024928c2be001a9e580065af3010000000000150ac000521df0154d97ab40013b218004cbb3010000000000127a400045ce9014928c2be001aa1680065ba9000000000000150ce800522630054d97ab40013b408004cc29000000000000127bf80045d4d004928c2be001aa3780065c24ff0000000000150e5800522baff54d97ab40013b550004cc78ff0000000000127d200045d90ff4928c2be001aa4500065c56fe0000000000150ef000522defe54d97ab40013b5d8004cc98fe0000000000127da00045dacfe4928c2be001aa4780065c62fd0000000000150f1000522e6fd54d97ab40013b5f8004cc9efd0000000000127db80045db0fd4928c2be001aa5580065c94fc0000000000150fa8005230cfc54d97ab40013b680004ccc0fc0000000000127e300045dccfc4928c2be001aa6080065cbefb00000000001510280052328fb54d97ab40013b6e8004ccdafb0000000000127e900045de2fb4928c2be001aa6880065cdcfa0000000000151080005233efa54d97ab40013b740004cceefa0000000000127ee00045df4fa4928c2be001aa7680065d10f900000000001511180052364f954d97ab40013b7c8004cd0ef90000000000127f580045e10f94928c2be001aa7e80065d2ef80000000000151178005237af854d97ab40013b818004cd22f80000000000127fa00045e20f84928c2be001aa9700065d8af7000000000015128800523bcf754d97ab40013b910004cd5ef700000000001280800045e52f74928c2be001aabb00065e10f60000000000151418005241cf654d97ab40013ba78004cdb4f600000000001281c00045e9af64928c2be001aad080065e62f500000000001515100052458f554d97ab40013bb58004cde8f500000000001282880045ec6f54928c2be001aadb80065e8cf400000000001515900052474f454d97ab40013bbc0004ce02f400000000001282e80045edef44928c2be001ab0500065f26f3000000000015175800524e4f354d97ab40013bd60004ce66f300000000001284600045f30f34928c2be001ab3c00065ff4f200000000001519c00052578f254d97ab40013bf88004ceeaf200000000001286480045fa0f24928c2be001ab578006605af10000000000151af800525c2f154d97ab40013c0a0004cf2cf100000000001287400045fd8f14928c2be001ab6800066098f00000000000151bb000525eef054d97ab40013c148004cf54f000000000001287d80045ffaf04928c2be001ab81000660f6ef0000000000151cc80052632ef54d97ab40013c240004cf90ef00000000001288b8004602cef4928c2be001ab9700066148ee0000000000151dc0005266cee54d97ab40013c320004cfc4ee0000000000128980004605aee4928c2be001abe40006626aed0000000000152120005273ced54d97ab40013c628004d07eed0000000000128c3800460f6ed4928c2be001abea0006627eec0000000000152160005274cec54d97ab40013c660004d08cec0000000000128c680046102ec4928c2be001ac0b000662faeb00000000001522d000527a4eb54d97ab40013c7a8004d0daeb0000000000128d900046146eb4928c2be001ac2680066362ea000000000015240800527f0ea54d97ab40013c8c0004d11eea0000000000128e90004617eea4928c2be001ac2f00066380e900000000001524680052806e954d97ab40013c918004d132e90000000000128ed8004618ee94928c2be001ac45000663d4e800000000001525600052842e854d97ab40013c9f8004d166e80000000000128fa000461bce84928c2be001ac610006643ce70000000000152698005288ce754d97ab40013cb08004d1aae7000000000012909800461f4e74928c2be001ac8a800664d8e6000000000015286800528fce654d97ab40013ccb0004d20ee600000000001292100046248e64928c2be001ac90000664ece500000000001528a8005290ce554d97ab40013cce8004d21ae500000000001292400046254e54928c2be001ac988006650ce400000000001529080052922e454d97ab40013cd38004d22ee400000000001292900046264e44928c2be001aca380066534e300000000001529800052940e354d97ab40013cda8004d24ae300000000001292f0004627ae34928c2be001acb180066568e20000000000152a200052964e254d97ab40013ce38004d26ae200000000001293700046296e24928c2be001acb400066574e10000000000152a38005296ce154d97ab40013ce50004d272e10000000000129388004629ce14928c2be001acc2000665a8e00000000000152ad80052992e054d97ab40013cee0004d292e0000000000012940800462b8e04928c2be001accd000665d2df0000000000152b5800529b0df54d97ab40013cf48004d2aedf000000000012946800462d0df4928c2be001acdb00066606de0000000000152bf000529d6de54d97ab40013cfd8004d2d0de00000000001294e800462ecde4928c2be001acec00066644dd0000000000152ca80052a02dd54d97ab40013d080004d2f8dd0000000000129580004630edd4928c2be001acff8006668cdc0000000000152d880052a36dc54d97ab40013d140004d326dc00000000001296280046336dc4928c2be001ad15800666e0db0000000000152e800052a72db54d97ab40013d220004d35cdb00000000001296f80046362db4928c2be001ad290006672ada0000000000152f580052aa8da54d97ab40013d2e8004d38ada00000000001297a8004638ada4928c2be001ad2e8006673ed90000000000152f980052ab6d954d97ab40013d320004d398d900000000001297d80046396d94928c2be001ad370006675ed80000000000152ff80052accd854d97ab40013d370004d3acd8000000000012982000463a6d84928c2be001ad3f8006677cd700000000001530580052ae4d754d97ab40013d3c8004d3c0d7000000000012987000463b8d74928c2be001ad7480066844d600000000001532a80052b72d654d97ab40013d5e0004d440d60000000000129a480046424d64928c2be001ad8500066882d500000000001533600052ba0d554d97ab40013d688004d468d50000000000129ae00046446d54928c2be001ad8b00066896d400000000001533a00052baed454d97ab40013d6c0004d476d40000000000129b180046450d44928c2be001ad9e800668e0d300000000001534800052be2d354d97ab40013d780004d4a4d30000000000129bc80046478d34928c2be001adac80066914d200000000001535180052c08d254d97ab40013d810004d4c6d20000000000129c400046494d24928c2be001adaf0006691ed100000000001535380052c10d154d97ab40013d828004d4ccd10000000000129c58004649ad14928c2be001add10006699cd000000000001536b00052c6ad054d97ab40013d980004d51ed00000000000129d8800464ded04928c2be001add6800669b2cf00000000001536f00052c7acf54d97ab40013d9b8004d52acf0000000000129dc000464eacf4928c2be001adf280066a1ace00000000001538280052cc4ce54d97ab40013dad0004d56ece0000000000129eb80046522ce4928c2be001ae0300066a5acd00000000001538e80052cf2cd54d97ab40013db78004d596cd0000000000129f500046544cd4928c2be001ae2d80066af6cc0000000000153ac00052d64cc54d97ab40013dd20004d5fccc000000000012a0c8004659acc4928c2be001ae4f00066b76cb0000000000153c380052dbecb54d97ab40013de70004d64ccb000000000012a1f800465decb4928c2be001ae5480066b8aca0000000000153c780052dceca54d97ab40013dea8004d65aca000000000012a23000465eaca4928c2be001ae6580066bcac90000000000153d380052dfac954d97ab40013df50004d682c9000000000012a2c8004660cc94928c2be001ae8180066c32c80000000000153e700052e46c854d97ab40013e070004d6c6c8000000000012a3c00046646c84928c2be001ae8f80066c68c70000000000153f100052e6cc754d97ab40013e0f8004d6e8c7000000000012a4400046662c74928c2be001ae9b00066c92c60000000000153f880052e8ac654d97ab40013e170004d702c6000000000012a4a8004667ac64928c2be001aea380066cb0c50000000000153fe80052ea2c554d97ab40013e1c0004d718c5000000000012a4f0004668ac54928c2be001aeac00066cd0c400000000001540480052eb8c454d97ab40013e218004d72cc4000000000012a540004669cc44928c2be001aec500066d30c300000000001541680052efcc354d97ab40013e318004d768c3000000000012a62000466cec34928c2be001aef800066deec200000000001543a00052f86c254d97ab40013e510004d7e2c2000000000012a7e80046736c24928c2be001af2280066e8cc100000000001545780052ff8c154d97ab40013e6c0004d848c1000000000012a968004678cc14928c2be001af6380066f80c0000000000015485000530a6c054d97ab40013e948004d8e4c0000000000012abb00046810c0492892be001a7a8800640f2bf4da97ab40013ea10004edfabf000000000012ac680046838bf492892be001a7be80064142be4da97ab40013eaf8004ee32be000000000012ad300046866be492892be001a7d20006418abd4da97ab40013ebc0004ee64bd000000000012ade0004688ebd492892be001a80100064236bc4da97ab40013eda0004eedabc000000000012af9800468f0bc492892be001a82a800642d0bb4da97ab40013ef50004ef44bb000000000012b1180046946bb492892be001a84600064336ba4da97ab40013f068004ef8aba000000000012b2180046980ba492892be001a85c00064388b94da97ab40013f150004efc2b9000000000012b2e000469aeb9492892be001a88e0006443eb84da97ab40013f350004f040b8000000000012b4b00046a16b8492892be001a8a180064486b74da97ab40013f418004f072b7000000000012b5600046a40b7492892be001a8af800644bab64da97ab40013f4a8004f096b6000000000012b5e00046a5cb6492892be001a8c300064502b54da97ab40013f570004f0c6b5000000000012b6980046a84b5492892be001a8d100064534b44da97ab40013f600004f0eab4000000000012b7180046aa2b4492892be001a8d900064554b34da97ab40013f658004f100b3000000000012b7680046ab4b3492892be001a8fd800645d8b24da97ab40013f7d0004f15ab2000000000012b8b00046afeb2492892be001a903000645ecb14da97ab40013f808004f16ab1000000000012b8e80046b0ab1492892be001a95680064720b04da97ab40013fb68004f23eb0000000000012bbe80046bb8b0492892be001a95f00064740af4da97ab40013fbc0004f252af000000000012bc380046bcaaf492892be001a9780006479cae4da97ab40013fcc0004f292ae000000000012bd200046bfeae492892be001a97a800647a6ad4da97ab40013fce0004f29aad000000000012bd380046c04ad492892be001a988800647daac4da97ab40013fd70004f2bcac000000000012bdb80046c22ac492892be001a9a200064836ab4da97ab40013fe70004f2fcab000000000012bea00046c56ab492892be001a9a480064840aa4da97ab40013fe90004f304aa000000000012bec00046c5caa492892be001a9ce800648dca94da97ab400140040004f36ea9000000000012c0400046cb2a9492892be001a9f000064958a84da97ab400140198004f3c4a8000000000012c1780046cf8a8492892be001a9fe0006498aa74da97ab400140228004f3e6a7000000000012c1f80046d16a7492892be001aa1a000649f2a64da97ab400140348004f42ea6000000000012c3000046d50a6492892be001aa4a00064aa2a54da97ab400140538004f4a6a5000000000012c4b80046db4a5492892be001aa5280064ac0a44da97ab400140590004f4bca4000000000012c5000046dc6a4492892be001aa9e80064bd8a34da97ab4001408a0004f57ca3000000000012c7c00046e64a3492892be001aaba80064c40a24da97ab4001409c0004f5c4a2000000000012c8c80046e9ea2492892be001aac880064c74a14da97ab400140a50004f5e8a1000000000012c9480046ebca1492892be001aad980064cb2a04da97ab400140b00004f612a0000000000012c9e00046edea0492892be001aaed00064cfa9f4da97ab400140bc8004f6449f000000000012ca980046f089f492892be001aaf300064d109e4da97ab400140c00004f6549e000000000012cad00046f149e492892be001ab0380064d4e9d4da97ab400140cb0004f67e9d000000000012cb680046f389d492892be001ab2580064dca9c4da97ab400140e10004f6d49c000000000012cca00046f7e9c492892be001ab3980064e149b4da97ab400140ed8004f7069b000000000012cd580046fa69b492892be001ab4a80064e529a4da97ab400140f88004f7329a000000000012cdf80046fca9a492892be001ab5880064e86994da97ab400141020004f75499000000000012ce780046fe899492892be001ab6c00064ece984da97ab4001410e8004f78898000000000012cf30004701098492892be001ab8e00064f4c974da97ab400141248004f7de97000000000012d068004705897492892be001ab9c80064f80964da97ab4001412d8004f80296000000000012d0f0004707696492892be001ab9f00064f8a954da97ab4001412f8004f80895000000000012d108004707c95492892be001abad80064fbe944da97ab400141388004f82c94000000000012d188004709894492892be001abc70006501c934da97ab400141490004f86e93000000000012d27800470ce93492892be001abc980065028924da97ab4001414b0004f87492000000000012d29000470d492492892be001abcf8006503c914da97ab4001414e8004f88291000000000012d2c800470e091492892be001abec000650a4904da97ab400141610004f8ca90000000000012d3c8004711a90492892be001abf4800650c48f4da97ab400141668004f8e08f000000000012d418004712c8f492892be001ac02800650f88e4da97ab4001416f8004f9048e000000000012d4a0004714a8e492892be001ac46800651f48d4da97ab4001419b8004f9b28d000000000012d71000471d88d492892be001ac4f000652128c4da97ab400141a10004f9c68c000000000012d76000471ea8c492892be001ac58000652328b4da97ab400141a68004f9dc8b000000000012d7b000471fc8b492892be001ac630006525c8a4da97ab400141ae0004f9fa8a000000000012d81800472148a492892be001ac7a000652b0894da97ab400141bc8004fa3489000000000012d8f0004724489492892be001ac968006531a884da97ab400141cf0004fa7c88000000000012d9f8004727e88492892be001aca48006534e874da97ab400141d80004faa087000000000012da78004729c87492892be001acb880065398864da97ab400141e50004fad286000000000012db3000472c686492892be001acf480065474854da97ab4001420b8004fb6a85000000000012dd58004734285492892be001ad0e800654d2844da97ab4001421c0004fbac84000000000012de48004737884492892be001ad1c80065508834da97ab400142258004fbd083000000000012ded0004739683492892be001ad1f80065512824da97ab400142270004fbd882000000000012dee8004739c82492892be001ad47800655a6814da97ab400142410004fc3e81000000000012e05800473f081492892be001ad6d0006562e804da97ab400142590004fc9c80000000000012e1b0004743e80492892be001ad72800656447f4da97ab4001425d0004fcaa7f000000000012e1e8004744a7f492892be001adc9000657827e4da97ab400142948004fd847e000000000012e50000474fc7e492892be001adcb8006578c7d4da97ab400142960004fd8c7d000000000012e52000475027d492892be001add1800657a27c4da97ab4001429a0004fd9a7c000000000012e550004750e7c492892be001adf70006582a7b4da97ab400142b20004fdfa7b000000000012e6b0004755c7b492892be001ae19800658aa7a4da97ab400142c88004fe507a000000000012e7e800475a47a492892be001ae22000658ca794da97ab400142ce0004fe6679000000000012e83800475b679492892be001ae27800658e0784da97ab400142d18004fe7678000000000012e87000475c278492892be001ae30800658fe774da97ab400142d70004fe8c77000000000012e8c000475d477492892be001ae70000659e8764da97ab400143000004ff2c76000000000012eb08004765a76492892be001ae75800659fe754da97ab400143040004ff3a75000000000012eb40004766675492892be001ae7e00065a1e744da97ab400143098004ff5074000000000012eb90004767874492892be001ae9280065a68734da97ab400143168004ff8473000000000012ec4800476a273492892be001aebe00065b08724da97ab400143328004fff272000000000012edd800476fc72492892be001aedd80065b7e714da97ab400143470005004271000000000012ef00004773e71492892be001aee900065ba8704da97ab4001434e8005006070000000000012ef70004775670492892be001aef780065bde6f4da97ab40014357800500866f000000000012eff000477746f492892be001aefa80065be86e4da97ab400143598005008c6e000000000012f010004777a6e492892be001af0080065bfe6d4da97ab4001435d8005009c6d000000000012f04000477866d492892be001af2600065c886c4da97ab40014375800500fa6c000000000012f1a000477d46c492892be001af3480065cbe6b4da97ab4001437f000501206b000000000012f22800477f46b492892be001af4000065ce86a4da97ab400143868005013c6a000000000012f290004780c6a492892be001af4900065d08694da97ab4001438c0005015269000000000012f2e0004781e69492892be001af5180065d28684da97ab400143918005016a68000000000012f330004783068492892be001afa000065e4a674da97ab400143c40005023067000000000012f60800478d467492892be001afe300065f40664da97ab400143ef800502da66000000000012f870004795e66492892be001aff780065f8a654da97ab400143fc8005030e65000000000012f930004798a65492892be001b00000065fac644da97ab400144020005032464000000000012f980004799c64492892be001b00600065fc0634da97ab400144060005033263000000000012f9b800479a863492892be001b00f00065fe0624da97ab4001440b8005034862000000000012fa0800479ba62492892be001b03200066062614da97ab40014422000503a261000000000012fb480047a0261492892be001b05d80066104604da97ab4001443e8005041060000000000012fce00047a5e60000000000023add8008d4ba5f492830be001ac7b800631465f000000000012fe200047aa85f000000000023afc0008d5625e492830be001ac98800631ac5e000000000012ff300047ae45e000000000023b0e0008d5c65d492830be001aca9800631ea5d000000000012ffd00047b0a5d000000000023b3b8008d6c25c492830be001acd5000632865c00000000001301680047b645c000000000023b4b0008d7185b492830be001ace3800632ba5b00000000001301f00047b845b000000000023b570008d75a5a492830be001acef000632e25a00000000001302600047b9c5a000000000023b788008d81459492830be001ad0f000633545900000000001303880047be059000000000023b848008d85858492830be001ad1a8006337e5800000000001303f80047bf858000000000023ba60008d91257492830be001ad3a800633f05700000000001305200047c3a57000000000023bbb0008d98856492830be001ad4f000634385600000000001305e00047c6656000000000023bc18008d9aa55492830be001ad548006344e5500000000001306180047c7255000000000023bf80008dada54492830be001ad89000635085400000000001308000047ce054000000000023c0d8008db5053492830be001ad9d800635505300000000001308c00047d0c53000000000023c260008dbd852492830be001adb4800635a45200000000001309980047d3c52000000000023c3b0008dc4e51492830be001adc9000635ec510000000000130a580047d6851000000000023c448008dc8050492830be001add18006360c500000000000130aa80047d7a50000000000023c788008dda24f492830be001ae03000636bc4f0000000000130c780047de24f000000000023c818008ddd44e492830be001ae0c000636dc4e0000000000130cc80047df64e000000000023c970008de4c4d492830be001ae20800637264d0000000000130d880047e204d000000000023cce0008df7e4c492830be001ae55000637e04c0000000000130f780047e904c000000000023cfc0008e07c4b492830be001ae810006387e4b00000000001311100047eec4b000000000023d0b0008e0d24a492830be001ae8f800638b24a00000000001311980047f0c4a000000000023d300008e19e49492830be001aeb2800639304900000000001312e00047f5649000000000023d4f0008e24848492830be001aed0000639984800000000001313f80047f9448000000000023d5e0008e29e47492830be001aede800639cc4700000000001314800047fb247000000000023d708008e30446492830be001aef000063a0c4600000000001315200047fd846000000000023d860008e37c45492830be001af0500063a544500000000001315e0004800245000000000023d8c8008e39e44492830be001af0a80063a6a440000000000131618004801044000000000023db48008e47c43492830be001af3100063af2430000000000131780004806043000000000023dfb0008e60642492830be001af7480063be44200000000001319f800480ee42000000000023e1a0008e6b241492830be001af9200063c4e410000000000131b10004812e41000000000023e208008e6d440492830be001af9800063c62400000000000131b48004813a40000000000023e360008e74c3f492830be001afac80063cac3f0000000000131c0800481663f000000000023e458008e7a23e492830be001afbb00063ce03e0000000000131c9000481843e000000000023e488008e7b43d492830be001afbe00063cec3d0000000000131cb0004818a3d000000000023e7d0008e8d83c492830be001aff080063d9e3c0000000000131e8000481f43c000000000023ea20008e9a63b492830be001b01400063e1c3b0000000000131fd000482403b000000000023ec10008ea523a492830be001b03180063e863a00000000001320e0004827e3a000000000023eca8008ea8639492830be001b03a80063ea6390000000000132138004829039000000000023ee38008eb1038492830be001b05200063efa38000000000013221800482c238000000000023f028008ebbc37492830be001b06f80063f64370000000000132328004830237000000000023f370008ece236492830be001b0a200064018360000000000132500004836c36000000000023f6f0008ee1835492830be001b0d7800640d83500000000001326f800483dc35000000000023f850008ee9234492830be001b0ec800641223400000000001327b8004840834000000000023f8e8008eec633492830be001b0f500064142330000000000132810004841c33000000000023f948008eee832492830be001b0fb00064158320000000000132848004842832000000000023fd90008f06631492830be001b13c80064242310000000000132aa800484b231000000000023fe90008f0bc30492830be001b14b80064276300000000000132b3800484d230000000000023fec0008f0ce2f492830be001b14e800642822f0000000000132b5000484d82f000000000023ff20008f0f02e492830be001b154800642962e0000000000132b8800484e42e0000000000240080008f16a2d492830be001b169800642e02d0000000000132c5000485102d00000000002402a8008f2282c492830be001b18a000643562c0000000000132d8000485562c00000000002404a0008f2d62b492830be001b1a8000643c02b0000000000132e9800485962b0000000000240660008f3722a492830be001b1c3000644202a0000000000132f9800485ce2a0000000000240758008f3ca29492830be001b1d20006445629000000000013302000485ee2900000000002407f0008f3fe28492830be001b1db000644762800000000001330780048600280000000000240888008f43227492830be001b1e4000644962700000000001330c80048614270000000000240c40008f57e26492830be001b21d000645622600000000001332e0004868c260000000000240cd8008f5b225492830be001b22600064582250000000000133330004869e250000000000240f30008f68424492830be001b2498006460224000000000013348000486ea240000000000241060008f6ec23492830be001b25b800646422300000000001335280048710230000000000241160008f74422492830be001b26b000646782200000000001335b80048730220000000000241228008f78a21492830be001b277000646a4210000000000133628004874a2100000000002412c0008f7be20492830be001b280000646c4200000000000133680004875c2000000000002413b8008f8161f492830be001b28f000646f81f0000000000133708004877c1f0000000000241450008f84a1e492830be001b2980006471a1e000000000013376000487901e0000000000241740008f9501d492830be001b2c5000647ba1d000000000013390800487ee1d00000000002419a0008fa221c492830be001b2e90006483c1c0000000000133a58004883c1c0000000000241c00008faf41b492830be001b30d000648bc1b0000000000133ba800488881b0000000000241c98008fb2a1a492830be001b316800648dc1a0000000000133c00004889a1a0000000000241df8008fba419492830be001b32b80064928190000000000133cc000488c8190000000000241f90008fc3018492830be001b3438006497e180000000000133da800488fa1800000000002421f0008fd0417492830be001b36800064a00170000000000133ef80048946170000000000242220008fd1616492830be001b36b00064a0a160000000000133f18004894e160000000000242618008fe7615492830be001b3a780064ae215000000000013415000489cc150000000000242778008fef014492830be001b3bc80064b2e14000000000013421000489fa140000000000242ad8009001c13492830be001b3f000064be61300000000001343f80048a66130000000000242c08009008612492830be001b40200064c281200000000001344a00048a8c120000000000242d70009010211492830be001b41780064c741100000000001345680048aba110000000000242dd8009012610492830be001b41d80064c8a1000000000001345a00048ac6100000000000242e0800901380f492830be001b42080064c940f00000000001345b80048ace0f000000000024336800903140e492830be001b47280064db80e00000000001348c00048b7a0e000000000024350000903a20d492830be001b48b00064e100d00000000001349a00048bae0d0000000000243668009041e0c492830be001b4a080064e5c0c0000000000134a680048bda0c00000000002438c800904f40b492830be001b4c500064ede0b0000000000134bc00048c280b0000000000243a6000905820a492830be001b4dd00064f360a0000000000134ca00048c5c0a0000000000243c60009063209492830be001b4fc00064fa2090000000000134dc00048c9c090000000000243ec8009070808492830be001b52080065026080000000000134f180048cea080000000000243fc8009076207492830be001b52f8006505c070000000000134fa80048d0a07000000000024410000907cc06492830be001b5420006509e0600000000001350500048d300600000000002444d0009091e05492830be001b57c0006516e0500000000001352700048dac0500000000002445d0009097804492830be001b58b800651a40400000000001353000048dcc0400000000002447d00090a2a03492830be001b5aa000652120300000000001354200048e0c0300000000002449680090ab802492830be001b5c28006526a0200000000001355080048e40020000000000244ad00090b3601492830be001b5d8000652b60100000000001355d00048e6e010000000000244b700090b6c00492830be001b5e1800652d80000000000001356280048e8200
def c257_86753 : ℕ := 0x447748a8003680b000b2c3f1c00000000001d9d200071b511c447748a80036837000b2ccb1b00000000001d9e680071b9f1b447748a80036863800b2d591a00000000001d9fb00071bed1a447748a800368cb000b2e9f1900000000001da2b00071ca319447748a800369a9800b315d1800000000001da9280071e2918447748a800369c7800b31bb1700000000001daa080071e5d17447748a800369f4000b32471600000000001dab500071eab16447748a80036a20800b32d51500000000001daca00071ef915447748a80036a5c000b338f1400000000001dae580071f6314447748a80036b3b800b36511300000000001db4d800720eb13447748a80036b68000b36dd1200000000001db620007213912447748a80036bb2800b37c91100000000001db85000721bd11447748a80036c48000b39a11000000000001dbca000722c310447748a80036c66000b39ff0f00000000001dbd8000722f70f447748a80036c93000b3a8d0e00000000001dbed000723470e447748a80036cfb800b3bd70d00000000001dc1d800723ff0d447748a80036d46800b3cc30c00000000001dc40800724830c447748a80036d55800b3cf30b00000000001dc478007249d0b447748a80036e27800b3f8b0a00000000001dca90007260d0a447748a80036e36800b3fb90900000000001dcb00007262709447748a80036ebe000b41650800000000001dcef0007271508447748a80037018800b45ab0700000000001dd900007297707447748a800370ce000b47e70600000000001dde480072ab506447748a80037129000b49070500000000001de0e80072b5505447748a80037165800b49c50400000000001de2b00072bbf04447748a800371c0800b4ae50300000000001de5500072c5f03447748a800372a4800b4db30200000000001debf00072def02447748a800373d5000b51750100000000001df4c8007300701447748a8003746d800b53570000000000001df938007311300447748a80037525000b559aff00000000001dfe900073254ff447748a8003759f800b571cfe00000000001e0218007332cfe447748a8003760b000b586efd00000000001e053800733e8fd447748a80037657800b5960fc00000000001e07780073470fc447748a800376f1800b5b46fb00000000001e0be8007357efb447748a8003773e800b5c38fa00000000001e0e280073604fa447748a8003834b000b7486f900000000001e0f800073656f9447748a80038474800b782cf800000000001e18000073858f8447748a800385ae800b7c06f700000000001e21000073a78f7447748a800385de000b7c9cf600000000001e22580073acaf6447748a8003860d000b7d30f500000000001e23b00073b1cf5447748a800386aa800b7f1ef400000000001e28380073c2cf4447748a80038739000b80dcf300000000001e2c480073d22f3447748a80038797800b8206f200000000001e2ef80073dc6f2447748a80038875800b84bef100000000001e35500073f46f1447748a80038885000b84eef000000000001e35c80073f60f0447748a80038914000b86b0ef00000000001e39d80074058ef447748a80038993000b883eee00000000001e3d800074134ee447748a80038ab1800b8bc2ed00000000001e45b00074324ed447748a80038b21000b8d20ec00000000001e48e000743e4ec447748a80038b41000b8d84eb00000000001e49c8007441ceb447748a80038b51000b8db6ea00000000001e4a400074438ea447748a80038b71000b8e1ae900000000001e4b28007446ee9447748a80038c31000b9074e800000000001e50a800745bae8447748a80038d01000b9302e700000000001e56980074722e7447748a80038d21000b9366e600000000001e5788007475ae6447748a80038e12000b965ae500000000001e5e6800748fce5447748a80038e22000b968ce400000000001e5ee00074916e4447748a80038f34000b99e8e300000000001e66b80074af0e3447748a80038f64000b9a80e200000000001e68180074b44e2447748a80038ff5800b9c48e100000000001e6c400074c40e1447748a80039097800b9e44e000000000001e70e00074d58e0447748a800390c8000b9edcdf00000000001e72400074dacdf447748a8003920c000ba2d6de00000000001e7b880074fdcde447748a800392cf800ba53add00000000001e8120007512edd447748a800393a3000ba7d2dc00000000001e8730007529cdc447748a80039425800ba96cdb00000000001e8ae8007537edb447748a80039467000baa3ada00000000001e8cc800753f0da447748a800394c9000bab6cd900000000001e8f98007549ad9447748a8003951b000bac6ed800000000001e91f00075526d8447748a800395ae800bae3cd700000000001e96200075626d7447748a800395be800bae70d600000000001e96980075642d64477b6a80039610800bc7c2d500000000001e98f800756d0d54477b6a80039683800bc92ed400000000001e9c400075796d44477b6a800396d6000bca32d300000000001e9e980075824d34477b6a80039749000bcba0d200000000001ea1e000758ecd24477b6a800397fe000bcdded100000000001ea7100075a26d14477b6a800398a3000bcfe8d000000000001eabc80075b44d04477b6a80039938000bd1c0cf00000000001eb0080075c44cf4477b6a800399bc800bd364ce00000000001eb3d80075d2ace4477b6a80039a30800bd4d4cd00000000001eb7280075df2cd4477b6a80039a62000bd572cc00000000001eb8900075e48cc4477b6a80039b5b800bd886cb00000000001ebfb00075ff8cb4477b6a80039b7c800bd8f0ca00000000001ec0a80076030ca4477b6a80039b8d000bd924c900000000001ec120007604ec94477b6a80039be0800bda2cc800000000001ec38000760dec84477b6a80039c76800bdc08c700000000001ec7c800761e2c74477b6a80039ca8800bdca6c600000000001ec9380076238c64477b6a80039cda800bdd46c500000000001ecaa8007628ec54477b6a80039d4f800bdeb8c400000000001ece000076358c44477b6a80039d71000bdf22c300000000001ecef80076392c34477b6a80039e18000be134c200000000001ed3c000764b4c24477b6a80039e9e000be2dcc100000000001ed798007659cc14477b6a80039ed0800be37cc000000000001ed90800765f2c04477b6a80039f13800be450bf00000000001edaf00076666bf4477b6a80039f67800be55abe00000000001edd5800766f8be4477b6a8003a075000be8b0bd00000000001ee50800768cabd4477b6a8003a10c800bea90bc00000000001ee96000769d0bc4477b6a8003a161000beb9cbb00000000001eebc80076a62bb4477b6a8003a193800bec3cba00000000001eed400076ababa4477b6a8003a20a000bedb4b900000000001ef0a00076b86b94477b6a8003a25e800beec0b800000000001ef3080076c18b84477b6a8003a2c4000bf002b700000000001ef5f00076cc8b74477b6a8003a33a800bf17ab600000000001ef9580076d96b64477b6a8003a35c800bf1e4b500000000001efa500076dd0b54477b6a8003a3c2800bf328b400000000001efd380076e80b44477b6a8003a406800bf400b300000000001eff280076ef6b34477daa8003b099800c3ee2b200000000001f00a00076f4eb24477daa8003b2c3800c45d4b100000000001f103800772feb14477daa8003b371000c4802b000000000001f15200077426b04477daa8003b3d9800c4952af00000000001f181000774d8af4477daa8003b3fc800c49c2ae00000000001f19080077514ae4477daa8003b4aa800c4bf0ad00000000001f1df8007763cad4477daa8003b4df000c4c9aac00000000001f1f700077696ac4477daa8003b5b0800c4f3aab00000000001f255800777faab4477daa8003b5d3800c4faaaa00000000001f26500077836aa4477daa8003b5e5000c4fe2a900000000001f26d00077854a94477daa8003b6eb800c532ea800000000001f2e380077a14a84477daa8003b70e800c539ea700000000001f2f300077a50a74477daa8003b816000c56eea600000000001f36a00077c10a64477daa8003b84b000c5796a500000000001f38180077c6aa54477daa8003b891000c5878a400000000001f3a180077ce2a44477daa8003b8c6000c5922a300000000001f3b900077d3ca34477daa8003ba03800c5d1ea200000000001f44800077f58a24477daa8003baa2800c5f1ea100000000001f49000078068a14477daa8003bafb000c603aa000000000001f4b8000780fea04477daa8003bb30000c60e49f00000000001f4d00007815a9f4477daa8003bc17000c63c89e00000000001f537800782e29e4477daa8003bc3a800c643a9d00000000001f5478007831e9d4477daa8003bcb6800c65ca9c00000000001f580000783f29c4477daa8003bcec000c66769b00000000001f5980007844e9b4477daa8003bdf7000c69d09a00000000001f610000786149a4477daa8003bf27000c6d9e9900000000001f6990007881a994477daa8003bf92000c6ef89800000000001f6c9800788d0984477daa8003c00f800c708a9700000000001f702000789a6974477daa8003c069000c71aa9600000000001f72a80078a40964477daa8003c11d000c73ec9500000000001f77b80078b72954477daa8003c140800c745e9400000000001f78b80078bae944477daa8003c260800c77fc9300000000001f80d80078d98934477daa8003c2bb000c791e9200000000001f83600078e32924477daa8003c339800c7ab49100000000001f86f00078f0a914477daa8003c35d800c7b289000000000001f87f00078f48904477daa8003c393800c7bd68f00000000001f89780078fa48f76de92a6003dd69800f42f88e00000000003c54c000edd9a8e447822a8003c412000d48268e00000000001f8d08007907c8e76de92a6003deb9800f48248d00000000003c660800ee2a08d447822a8003c558800d4c8e8d00000000001f963800792a88d76de92a6003df4f800f4a728c00000000003c6dc000ee4dc8c447822a8003c5ea000d4e848c00000000001f9a50007939e8c76de92a6003dfd2800f4c788b00000000003c669000ee6d28b447822a8003c669000d503a8b00000000001f9de800794788b76de92a6003dff8000f4d0c8a00000000003c68d800ee7628a447822a8003c68d800d50b88a00000000001f9ef000794b68a76de92a6003e030800f4de88900000000003c6c4000ee83889447822a8003c6c4000d51768900000000001fa07800795128976de92a6003e068800f4ec68800000000003c6fb000ee91088447822a8003c6fb000d52328800000000001fa20000795708876de92a6003e124800f51ac8700000000003c7b1000eebde87447822a8003c7b1000d54a88700000000001fa72800796a68776de92a6003e14a000f52408600000000003c7d5800eec6e86447822a8003c7d5800d55268600000000001fa83000796e68676de92a6003e1ce000f54488500000000003c855800eee6685447822a8003c855800d56e08500000000001fabc800797be8576de92a6003e23f000f56048400000000003c8c3800ef01684447822a8003c8c3800d585c8400000000001faee0007987a8476de92a6003e3b9000f5bd68300000000003ca32000ef5ba83447822a8003ca32000d5d4e8300000000001fb9380079aea8376de92a6003e404800f5d008200000000003ca7b800ef6dc82447822a8003ca7b800d5e4c8200000000001fbb480079b688276de92a6003e43d800f5de08100000000003cab2800ef7b681447822a8003cab2800d5f0a8100000000001fbcd00079bc68176de92a6003e476000f5ec08000000000003caea000ef88e80447822a8003caea000d5fc88000000000001fbe600079c248076de92a6003e49c000f5f567f00000000003cb0e800ef9207f447822a8003cb0e800d60487f00000000001fbf680079c627f76de92a6003e580000f62d87e00000000003cbeb800efc867e447822a8003cbeb800d63447e00000000001fc5a80079ddc7e76de92a6003e6b0000f67867d00000000003ccef000f01127d447822a8003cd13000d67407d00000000001fcdf80079fd27d76de92a6003e75c000f6a2a7c00000000003cd7c800f03a27c447822a8003cdb9800d69807c00000000001fd2a8007a0ee7c76de92a6003e7f4800f6c847b00000000003cdfa800f05ea7b447822a8003ce4e000d6b807b00000000001fd6d8007a1ea7b76de92a6003e82e000f6d667a00000000003ce29800f06c67a447822a8003ce85800d6c407a00000000001fd868007a24a7a76de92a6003e8b4000f6f767900000000003ce97800f08c679447822a8003cf07800d6e007900000000001fdc10007a3287976de92a6003e913800f70f07800000000003cee6800f0a3478447822a8003cf64800d6f427800000000001fdeb0007a3c67876de92a6003e94d000f71d27700000000003cf16000f0b1077447822a8003cf9c000d70027700000000001fe040007a4247776de92a6003e9d3000f73e47600000000003cf84800f0d1076447822a8003d01e800d71c47600000000001fe3e8007a5027676de92a6003eb1a000f78ea7500000000003d091800f11f275447822a8003d15b800d760c7500000000001fecd8007a71e7576de92a6003eb2d000f79367400000000003d0a1000f123a74447822a8003d16e000d764c7400000000001fed60007a73e7476de92a6003eb53800f79ce7300000000003d0c1000f12ce73447822a8003d193800d76ce7300000000001fee70007a77e7376de92a6003eb8d800f7ab27200000000003d0f0800f13ac72447822a8003d1cb800d778e7200000000001ff000007a7de7276de92a6003ebda800f7be27100000000003d130000f14d271447822a8003d216800d78927100000000001ff220007a85e7176de92a6003ec14800f7cc67000000000003d15f800f15ae70447822a8003d24e800d79547000000000001ff3b0007a8bc7076de92a6003ec3b000f7d5e6f00000000003d17f800f16426f447822a8003d274000d79d46f00000000001ff4c0007a8fc6f76de92a6003edd1000f839e6e00000000003d2cd800f1c526e447822a8003d3fe000d7f266e00000000001fffd8007ab9c6e76de92a6003ee7f000f864c6d00000000003d35d000f1eee6d447822a8003d4a7800d816e6d00000000002004a0007acbc6d76de92a6003f0da000f8f946c00000000003d54d800f27ee6c447822a8003d6f0800d89546c0000000000201518007b0a06c7fee92a6003fdf6800f5c586b00000000003d56d800ef4ae6b0000000000201628007b0e26b7fee92a6003fe32000f5d3c6a00000000003d59e000ef58a6a00000000002017c0007b1426a7fee92a6003febc800f5f4e6900000000003d60e800ef78c690000000000201b80007b224697fee92a6004000e000f645a6800000000003d720800efc70680000000000202498007b44a687fee92a60040022000f64a66700000000003d730800efcba670000000000202520007b46a677fee92a600400d5000f67546600000000003d7c2000eff546600000000002029f8007b58e667fee92a60040278000f6d966500000000003d916000f0566650000000000203540007b83a657fee92a60040368000f712e6400000000003d9d8800f08e0640000000000203bb8007b9c0647fee92a600403cc800f72ae6300000000003da2a000f0a54630000000000203e68007ba64637fee92a60040459000f74c66200000000003da9c000f0c5e620000000000204238007bb4a627fee92a60040495000f75ac6100000000003dacd000f0d3e6100000000002043d0007bbac617fee92a600405c3000f7a306000000000003dbc1800f119c600000000000204bf8007bd96607fee92a6004072e000f7f9c5f00000000003dce8800f16e05f00000000002055c0007bfe65f7fee92a60040756800f80365e00000000003dd09000f17765e00000000002056d0007c0285e7fee92a6004085d800f84245d00000000003ddde800f1b445d0000000000205de8007c1d65d7fee92a60040913800f86de5c00000000003de72800f1dea5c00000000002062d0007c2fe5c7fee92a60040aaa000f8cf25b00000000003dfbc800f23ce5b0000000000206dc8007c5945b7fee92a60040abe800f8d405a00000000003dfcd000f241a5a0000000000206e50007c5b65a435748a80040b24800f5a2c5900000000003e01f800f2594590000000000207110007c65c59435748a80040ca8000f5fe25800000000003e15a000f2b32580000000000207b88007c8d458435748a80040ddb800f64665700000000003e253800f2fa65700000000002083c8007cac857435748a80040ebd000f67ba5600000000003e30a800f32ea5600000000002089e0007cc3856435748a80040f4d000f69d85500000000003e37f800f3500550000000000208dc0007cd2255435748a80041127000f70d25400000000003e500000f3be0540000000000209a88007d02854435748a80041179800f720a5300000000003e543000f3d12530000000000209cc0007d0ae53435748a80041394000f79f65200000000003e6f8000f44e052000000000020ab40007d41c52435748a8004148d800f7da25100000000003e7c2800f487c51000000000020b1f8007d5b251435748a8004151f000f7fc65000000000003e838800f4a9a50000000000020b5e8007d6a050435748a80041587800f81504f00000000003e88d000f4c1c4f000000000020b8b8007d74a4f435748a800416d5800f863a4e00000000003e99c800f50f44e000000000020c1b8007d96a4e435748a80041791800f89004d00000000003ea35000f53ae4d000000000020c6c8007da9c4d435748a8004180f800f8ada4c00000000003ea9b000f55804c000000000020ca30007db6a4c435748a80041839800f8b784b00000000003eabd000f561c4b000000000020cb50007dbae4b435748a8004194a800f8f7c4a00000000003eb9a800f5a104a000000000020d2a8007dd6a4a435748a80041974800f901a4900000000003ebbd000f5aac49000000000020d3c8007ddb049435748a80041ab0000f94c04800000000003ecbd000f5f4048000000000020dc50007dfb24844776ca80041bc2800f633a4700000000003ed9b800ef81a4746186cc40023c5a0008e20847000000000020e3b0007e1704744776ca80041d00000f67d44600000000003ee9d800efc904646186cc40023cf28008e46646000000000020ec40007e3764644776ca80041d6a000f695e4500000000003eef3800efe0c4546186cc40023d258008e53045000000000020ef18007e4224544776ca80041dbf000f6a984400000000003ef38000eff3e4446186cc40023d4e8008e5d244000000000020f160007e4ae4444776ca80041e68800f6d0e4300000000003efc2000f01a04346186cc40023da00008e71643000000000020f5f8007e5c24344776ca80041f3d800f70244200000000003f06e800f049c4246186cc40023e068008e8ac42000000000020fbb0007e71c4244776ca8004207d800f74c64100000000003f172000f091a4146186cc40023ea08008eb0e410000000000210450007e9264144776ca800420bd800f75b44000000000003f1a6000f0a004046186cc40023ebf0008eb88400000000000210608007e98e4044776ca800420e8000f76523f00000000003f1c9000f0a9a3f46186cc40023ed38008ebda3f0000000000210730007e9d43f44776ca800421fe000f7a5a3e00000000003f2aa800f0e823e46186cc40023f598008edec3e0000000000210eb0007eb9a3e44776ca800422ff800f7e163d00000000003f37b800f121e3d46186cc40023fd58008efd63d00000000002115a0007ed3c3d44776ca8004232a800f7eb43c00000000003f39e000f12b83c46186cc40023fea0008f0283c00000000002116c8007ed823c44776ca80042401800f81d23b00000000003f44c800f15be3b46186cc400240518008f1c23b0000000000211c90007eee03b44776ca800424ee000f85403a00000000003f50d000f19103a46186cc400240c30008f3863a00000000002122f0007f0623a44776ca80042585000f87703900000000003f587800f1b303946186cc4002410c0008f4a6390000000000212708007f1583944776ca800425b0800f88103800000000003f5aa800f1bca3846186cc400241208008f4f8380000000000212830007f1a03844776ca800426f4800f8cc43700000000003f6b1800f20583746186cc400241bc8008f7643700000000002130e8007f3b03744776ca80042735800f8db43600000000003f6e6000f21423646186cc400241dc0008f7e03600000000002132a8007f41a3644776ca800427cd800f8fe83500000000003f761800f23623546186cc400242250008f9003500000000002136c0007f5103544776ca8004280e800f90da3400000000003f796000f244c3446186cc400242440008f97c340000000000213880007f57a3444776ca8004287b000f926c3300000000003f7ee000f25d23346186cc400242788008fa4c330000000000213b70007f62c3344776ca80042980000f96343200000000003f8c2000f297c3246186cc400242f60008fc3e320000000000214278007f7d43244776ca80042995800f96843100000000003f8d3800f29ca3146186cc400243008008fc66310000000000214310007f7f83144776ca800429c1000f97263000000000003f8f7000f2a663046186cc400243158008fcba300000000000214438007f8403044776ca80042ac6800f9af02f00000000003f9cb000f2e142f46186cc400243930008feac2f0000000000214b48007f9ea2f44776ca80042adc800f9b422e00000000003f9dd000f2e622e46186cc4002439d8008fed62e0000000000214bd8007fa0e2e44776ca80042b08000f9be42d00000000003fa00800f2efe2d46186cc400243b28008ff2a2d0000000000214d08007fa542d44776ca80042b4a000f9cd62c00000000003fa35800f2fea2c46186cc400243d20008ffa62c0000000000214ed0007fac02c44776ca80042ba1000f9e1c2b00000000003fa7c800f31242b46186cc400243fc0009004e2b0000000000215128007fb4e2b44776ca80042c50000fa0a42a00000000003fb0a800f339a2a46186cc400244508009019c2a00000000002155e0007fc6c2a44776ca80042ce9800fa2de2900000000003fb87000f35c02946186cc4002449a000902c0290000000000215a00007fd642944776ca80042e75000fa8982800000000003fcc7800f3b4e2846186cc40024558800905b22800000000002164a8007ffea2844776ca80042fbf800fad622700000000003fdd4000f3ff02746186cc400245f700090828270000000000216d9000802042744776ca8004302d800faefc2600000000003fe2d800f417e2646186cc4002462c800908fa26000000000021708800802b82644776ca80043070000faff22500000000003fe63000f426c2546186cc4002464c0009097a25000000000021725000803242544776ca8004314d000fb3262400000000003ff16800f45862446186cc400246b680090b1e240000000000217848008048c24447790a800423c4800f7cf82300000000003ff3a800f46262346186cc4002481b8008fbb823000000000021797800804d423447790a8004249f000f80202200000000003ffee800f49422246186cc400248868008fd5a220000000000217f70008063c22447790a800425a5800f83ee210000000000400c6800f4d002146186cc400249070008ff522100000000002186a000807f021447790a80042697000f876c2000000000004018d000f506e2046186cc4002497d00090120200000000000218d38008097e20447790a80042730800f89a61f00000000004020b800f52a01f46186cc400249c8800902481f00000000002191680080a7c1f447790a80042772800f8a9a1e000000000040242000f53901e46186cc400249e8800902c61e00000000002193380080aea1e447790a80042838800f8d781d0000000000402e5000f56621d46186cc40024a49800904421d00000000002198a00080c301d447790a8004287a800f8e6c1c00000000004031b800f57541c46186cc40024a6a000904c01c0000000000219a700080c9e1c447790a8004292b000f90fa1b0000000000403ac800f59d61b46186cc40024ac0000906141b0000000000219f400080dc21b447790a80042a08000f942e1a000000000040462800f5cfc1a46186cc40024b2c800907bc1a000000000021a5500080f301a447790a80042a34000f94d219000000000040487000f5d9e1946186cc40024b420009081019000000000021a6800080f7819447790a80042b80800f99a018000000000040598800f625a1846186cc40024be480090a8e18000000000021af98008119e18447790a80042d10800f9f6a170000000000406e2000f680c1746186cc40024ca880090d8c17000000000021ba88008143417447790a80042d69800fa0b41600000000004072b000f69501646186cc40024cd400090e3816000000000021bcf800814c616447790a80042eb8000fa58c1500000000004083e800f6e141546186cc40024d77800910ba15000000000021c61800816f015447790a80042f6b000fa822140000000000408d2000f70a01446186cc40024dcf8009121014000000000021cb00008181814447790a80043007800faa6813000000000040953000f72dc1346186cc40024e1c0009133e13000000000021cf48008191a13447790a8004308e000fac5a120000000000409c1800f74c61246186cc40024e5d8009144012000000000021d2f800819f8124477b6a800430ba800fad00110000000000409e6800f3dd41146186cc40024e738009149611000000000021d4300081a42114477b6a8004319b000fb04010000000000040a9f800f40fa1046186cc40024ee18009164410000000000021da500081bb6104477b6a8004331a000fb5ca0f000000000040bda800f46560f46186cc40024f9d000919220f000000000021e4c80081e2e0f4477b6a800433a1000fb7be0e000000000040c4a000f483c0e46186cc40024fdf00091a260e000000000021e8780081f0e0e4477b6a800434b0000fbbac0d000000000040d29000f4c0a0d46186cc4002506400091c2e0d000000000021efe000820ce0d4477b6a80043592800fbef20c000000000040de3800f4f360c46186cc400250d280091de00c000000000021f61000822440c4477b6a800436a3000fc2e20b000000000040ec3800f53060b46186cc4002515800091fea0b000000000021fd8800824080b4477b6a80043714800fc4880a000000000040f21000f549e0a46186cc4002518f800920c40a00000000002200a000824c20a4477b6a8004386a000fc97a0900000000004103a800f59660946186cc40025236800923540900000000002209f800826f8094477b6a80043880800fc9ce0800000000004104d000f59b80846186cc400252420009237e080000000000220a98008271e084477b6a800438ae000fca7607000000000041072800f5a5c0746186cc40025258000923d6070000000000220bd80082768074477b6a80043b17800fd3660600000000004126f000f63040646186cc4002538680092876060000000000221cb80082b66064477b6a80043ba1000fd564050000000000412e0000f64f20546186cc400253c98009297e0500000000002220780082c4a054477b6a80043c42000fd7b804000000000041364800f67320446186cc4002541880092ab40400000000002224e00082d52044477b6a80043d9b000fdcb803000000000041481000f6c080346186cc400254c180092d4a030000000000222e500082f8e034477b6a80043ef5000fe1ba0200000000004159e000f70e20246186cc4002556a80092fe20200000000002237c000831ca024477b6a80043fae000fe46801000000000041555000f737a0146186cc400255c580093144010000000000223cd000832fc014477b6a80044050800fe6c0000000000000415f0000f75c00046186cc400256148009327c000000000000224140008340800
def c257_67139 : ℕ := 0x11a4dd80440546600000000000ad10e802af7726000000000011afdc80442f9e5f0000000000ad7ac802b11ba5f00000000011c605004484f25e0000000000ae502002b46ac5e00000000011d9978044d0525d0000000000af0c9002b75725d00000000011ea82004511765c0000000000afaf7002b9ddc5c00000000011f02c804527485b0000000000afe60002bab685b000000000119fdd804468c05a0000000000b0a61002bdb125a00000000011ade700449f30590000000000b1305002bfd625900000000011ca3f80450d1c580000000000b2477802c42aa58000000000118f35004398ac570000000000b29bf002c57a05700000000011c29200445e2c560000000000b49d9802cd71c5600000000011ee4d80450656550000000000b652f802d43a8550000000001186a40043622a5468ccdae600bd3a6002f3b86540000000000b7b72802d9c0e54000000000118c72004378765368ccdae600bd783002f4af4530000000000b7f31002daaee5300000000011bb7400442cfc5268ccdae600bf6c9002fc7d6520000000000b9d83802e23565200000000011d658004494405168ccdae600c08ac80300f46510000000000baedc002e68365100000000011df618044b6f25068ccdae600c0eaf80302748500000000000bb4b0002e7f5a5000000000011ee860044f11a4f68ccdae600c18c280304f824f0000000000bbe74802ea6244f0000000001183840044e0ce4e68ccdae600c33ae0030bb084e0000000000bd62b802f04504e0000000001186820044ec904d68ccdae600c35bc8030c3404d0000000000bd82a002f0c3a4d000000000119588804527a04c68ccdae600c40120030ec844c0000000000be22c802f33fc4c0000000001182f380438ad84b68ccdae600c6a80003195f84b0000000000c08da802fcd924b0000000001192370043c5a84a68ccdae600c75310031c0ac4a0000000000c1334002ff6ac4a00000000011f01900452f5e4968ccdae600cb6f40032c748490000000000c52dc0030f372490000000001170688043784248435846ba00e21b48037b5c24868ccdae600cf7cb0033bfd0480000000000c8a090031ce8a4800000000011c4340044bc2047435846ba00e65238038bf744768ccdae600d35780034b5ea470000000000cc5970032bb084700000000011d1620044ef1046435846ba00e6fbf0038e9404668ccdae600d3f2b8034dc9e460000000000ccef58032e03c4600000000011db518045157845435846ba00e77be003908c04568ccdae600d467c0034f9ce450000000000cd6050032fc464500000000011e1f800452f2c44435846ba00e7d1800391dd64468ccdae600d4b6100350d56440000000000cdabf00330f0a4400000000011e54d00453c0c43435846ba00e7fc6803928664368ccdae600d4dd48035171e430000000000cdd1d80331872430000000001170010043b0e84268ccdae600d9ea5003659a2420000000000d25d9003439444200000000011a93680448ec84168ccdae600dcaf500370a74410000000000d50910034e2e64100000000011c1358044ebda4068ccdae600ddd8c003754a0400000000000d627c80352a0e40000000000117c1200442eae3f42681ae400e1a99803853ec3f68ccdae600deda40037a0163f0000000000d89e3003621ee3f0000000000d7200803567ac3f00000000011ac530044eab63e42681ae400e41400038ee463e68ccdae600e13ca803838703e0000000000daeee8036b60a3e0000000000d96c80035f9b63e00000000011b6ce0045138c3d42681ae400e49a500390fca3d68ccdae600e1c13803859863d0000000000db6fa0036d6363d0000000000d9ec50036196e3d0000000001178ab804415843c4a284ce400e743880395d983c68ccdae600e4bde8039186c3c0000000000ddfc88037795e3c0000000000dc7490036ba523c00000000011adb80044e4163b4a284ce400e9fd6803a0aa83b68ccdae600e76fe8039c4a23b0000000000e0996803820843b0000000000df0ca00375f223b00000000011b87c00450e003a4a284ce400ea8b0803a2dc63a68ccdae600e7fbe8039e7963a0000000000e1212803842703a0000000000df936803780943a461842c401c5215806d43bc3900000000011808000442c88394a284ce400eba6d803a51223968ccdae600e8e6a003a1672390000000000e1eea80386fec390000000000e04820037ad6e39461842c401c92ce006e3d443800000000011a80d8044c67a384a284ce400edb87003ad4243868ccdae600eaf1d003a98ec380000000000e3e9a0038ee90380000000000e23f400382a4c38461842c401cbc9b006ede703700000000011c199004529e6374a284ce400ef0e7803b28c23768ccdae600ec43c003aed32370000000000e53110039405c370000000000e384380387af437461842c401cc8a3806db0403600000000011815c004398f8364a287ee400efd06803b64ea3668ccdae600ecd4c003b1164360000000000e5a73003957e6360000000000e3e1c8038922c36461842c401cecfa006e3a9e350000000001197350043ed40354a287ee400f0fa3803baea83568ccdae600edfac003b5ab6350000000000e6c3f80399f02350000000000e4fc48038d84835461842c401d75668070420a3400000000011e93b004529a6344a287ee400f5586003cc37e3468ccdae600f24a8003c6df8340000000000eaf11803aa9f4340000000000e920e0039df8034461896c401d4e73807103c83300000000011743780447874334a28e0e400f6f97003d68403368ccdae600f4176003ced3e330000000000ec987803b13ac330000000000eaac7803a41ae33461896c401d7b028071af8032000000000118e718044df46324a28e0e400f86b1803dc4263268ccdae600f5849803d4866320000000000edfa1803b6bf6320000000000ec0b1803a98b232461896c401d9b2b00722b703100000000011a15e8045297a314a28e0e400f975e003e06783168ccdae600f68c2803d8a2e310000000000eef94803babae310000000000ed082003ad78031000000000117d9f00439e46304a28e0e400fb535003e89cc3068ccdae600f8650803df3be300000000000f07b5003c05d0300000000000ee6e2003b65f0300000000000ed2c9003b3058300000000001190ac8043e7da2f4a28e0e400fc642803ecdae2f68ccdae600f9729803e36f82f0000000000f1800003c46e02f0000000000ef708003ba64c2f0000000000ee2d8803b707a2f00000000011a7c2004441002e4a28e0e400fdaec003f1fee2e68ccdae600fab93803e886c2e0000000000f2bbd803c95b62e0000000000f0a99003bf4482e0000000000ef64e803bbe2c2e00000000011cad88044c8822d4a28e0e400ffa53803f9cf22d68ccdae600fca9a003f043a2d0000000000f49bf003d0d882d0000000000f2857003c6ad02d0000000000f13e3003c34462d00000000011d6aa8044f6282c4a28e0e401004e8803fc7102c68ccdae600fd50e003f2df02c0000000000f53db003d35e62c0000000000f325c003c92c02c0000000000f1dda003c5c102c00000000011e28d0045240e2b4a28e0e40100f8b803ff1682b68ccdae600fdf90803f57e02b0000000000f5e04803d5e7c2b0000000000f3c6e803cbae42b0000000000f27de803c84102b0000000001178b480435de82a4a2912e4010363f8040a5662a0000000000f7e73003de0002a0000000000f5afa803d34a22a0000000000f463f803cfd5a2a000000000117c9e80436cfa294a2912e401039df0040b3d8290000000000f81e7803dedcc290000000000f5e67003d4248290000000000f49a7803d0af42900000000011ac1f804423f2284a2912e401065d980416332280000000000fabdf803e9564280000000000f87fc003de800280000000000f7302803db0122800000000011c0390044715e274a2912e401078758041ad64270000000000fbda2003edc50270000000000f9994003e2e20270000000000f8482003df5f02700000000011dcad0044def4264a2912e401092cc8042166a260000000000fd6c5003f40b0260000000000fb27b803e9162260000000000f9d47003e58d62600000000011f13980452e18254a2912e4010a5d280426244250000000000fe8ec803f8930250000000000fc478803ed912250000000000faf2a803ea04225000000000117a5700452e0a24000000000100dbd80402996240000000000fe8f2803f6a72240000000000fd371803f311a2468ccdae60117ba60044db4a2362eaa2e6011222c8043d5c0230000000001083e00041fada23000000000105a9400412f52230000000001044750040f4542368ccdae601194d700453e762262eaa2e60113ad90044376822000000000109ba1804259c22200000000010721880418d0c22000000000105bd8804151b62268ccdae60117c548045b9742168caa2e6011676180453bc22168cb60e60114ef080446a442100000000010bfc90042ea30210000000001095e300421bb021000000000107f708041dfd62168ccdae6011919d80460e522060eaa2e60117c900045c8262068cae2e601172098044bd7c2000000000010d42580433b882000000000010aa0b00426c062000000000010937c80422fde2068ccdae601195e580461f641f68caa2e601180d30044ce3a1f00000000010d83e00434be61f00000000010ae1900427c2e1f00000000010978500423ffa1f523a1ec60218fbc0083061a1e7fff9ebc0121c5f8048008e1e68cae2e601196418045e8141e68cb9ee60117a050044f8141e68cc9ae60113e050044408e1e00000000010ee9c0043a5421e00000000010c27e0042cd761e00000000010abcd804290f61e523a1ec6021e3e900844e981d7fff9ebc01249360048b2c61d68cae2e6011c1c28046dc421d68cb20e6011b7108045a2961d68cc9ae601168a58044e93c1d00000000011187200444c641d00000000010ebe3804372721d00000000010d4f9804335581d523a1ec60220ea08084f54e1c7fff9ebc0125ff700490d3a1c68cae2e6011d7d60046c1ba1c68cbdee6011b06e8045f91e1c68cc9ae60117e4780453ed61c000000000112dad0044a1361c0000000001100e60043c62e1c00000000010e9de804388c41c4927cebe0129d11004970861b68cb20e6011fe55804777761b68cbdee6011dddd804682261b68ccdae6011a089804527d21b000000000114d908045209c1b68ccdae601149f480447aaa1b000000000111eaa80443cd21b0000000001107798043fb5e1b4927cebe012d5c2804a501e1a68cb20e6012351600486e1a1a68cb9ee60121b86804758941a0000000001182278045f2b61a68ccdae6011d6250045e41a1a68ccdae6011790680454abc1a0000000001152af00450c221a000000000113b358044c9e21a4927cebe012e426804a88e01968cb20e601242fc0048d1561968cb60e6012345580478f001968ccdae6011e3c000463e0419000000000118f810046280a1968ccdae60118f8100457f8c19000000000115fe3004540c2190000000001148570044fe4e194927febe012fc79804aaee81868cb20e601253a38048ca6c1868cbdee6012329b0047961c18000000000119a4900464bc81868ccdae60117fad0045a2f0180000000001168bc00456406180000000001151240045216e184927febe01319bb804b21f21768cb20e60126fda8048f09a1768cc5ce60123c268048043e1700000000011b55a8046b7de1768ccdae60119a9400460dfe1700000000011837f8045ceae17000000000116bc180458bae174927febe0135559004c0c561668cb20e6012a9570049d3f61668cc5ce601274fd8048e4a61600000000011ec818047941c1668ccdae6011d1658046e81a1600000000011ba068046a8001600000000011a1fd0046642a16492830be0135cfc004c83de1568cb60e6012b7f0004a85ba1568cbdee6012a16e804995aa1500000000011fa830047d38a1500000000011c7df8046df301500000000011afc200469b2215492830be013809f004d10a61468cb60e6012da5b804a1ce814000000000121b88804857761400000000011e8858047614e1400000000011d03a80471cc014492830be0138ae6804d39421368cb60e6012e449804a43ea1300000000012250f00487d841300000000011f1f0004786d61300000000011d9980047422213492830be01397a3804d6bf2125cfb60e6012f0d9004ba5101268cb60e6012e944004a84f812000000000122bbb0048982e1200000000011f6a9004799aa1200000000011de4b004754e212492830be013c69c004e25801168cb60e60131e37804c1d041168cbdee60130741004b376211000000000125734804945dc110000000001221a0004844e4110000000001209058047ff7611492830be013e119004e8e24105cfb60e601337cc804cc06a1068cb60e6013301a804b9bfe10000000000126fb88049a7cc100000000001239da8048a5741000000000012211e00485fa4107b6f1ac602521fc0090f6000f492860be01441ef80502cc00f68cb9ee60138e0c004d2e420f686be8e80135f1e804ce00c0f461896c4012e3ef004b80160f00000000012bcd3804adbd80f00000000012841f8049cd720f000000000126afb804986800f7b6f1ac60258970009289ba0e492860be01479bb805109840e68cb9ee6013c3db804e02940e686be8e80139469804db3800e461896c401317de804c4fa80e00000000012f054804ba99a0e00000000012b700004a98380e000000000129d95804a507e0e7b6f1ac6025a8eb809304980d492860be0148ab680514cb40d68cb9ee6013d43c004e43300d686be8e8013a4a1804df3d80d461896c401327ac804c8ed40d000000000130001004be8360d00000000012c67c004ad5ee0d00000000012acfb804a8df60d492892be014adf30051998c0c68cbdee6013e72a004e8e4e0c686c18e8013b774804e2ee20c461842c40133c35004cc9120c000000000130e7c804c1a240c00000000012d0dd004aff4c0c00000000012b74e004ab72a0c492892be0150b4a805309be0b68cbdee601440ea004ff06c0b686c18e80141058004f8f480b461842c401392de804e23000b000000000136452804d70e80b000000000132596004c50f40b000000000130b90804c07860b492892be015414b8053dec40a68cbdee601474d70050bd4c0a686c18e801443c500505b280a461842c4013c502004eeb240a0000000001395fb804e37380a00000000013569a004d144e0a000000000133c50804cca1e0a4928c2be015723c805544e40968cc1ce6014a3e60051c98209686c7ae80147260805176f809441844ea01461de805155f609461896c4013f272804fb9480900000000013c2fd004ef33209000000000138306004dc55a0900000000013687e804d7a7a094928c2be015dcdb8056aa560868cc1ce6014faa00053216808686caae8014c85a0052cd9e08441862ea014b7980052ac1a08461842c40144aaa8050f8640800000000014121b805026ea0800000000013ccfb804eec1c0800000000013b20c804ea018084928c2be0163e7500582d260768cc1ce601558300054941007686caae8015250400543ec807441862ea01513f580541caa07461842c4014a5168052613007000000000146b8580518bf80700000000014252900504b8a070000000001409bf804ffe2e074928f2be01665618058c85a0668cc1ce60156d770054e8b006686cdce80153a2c0054a44c06461842c4014b5aa0052a35c060000000001479d28051c5180600000000014312800507b5a060000000001415ad80502dcc064928f2be016b6c4005a0aea0568cc1ce6015bb4000561cd805686cdce801587360055d77605461842c401500c80053cf160500000000014c4120052ed9605000000000147a5980519f0e05000000000145e7900515062054928f2be016bda7805a26380468cc1ce6015c1d5805636ee04686cdce80158dbb8055f17604461842c401507238053e8740400000000014ca5b005306b00400000000014808b8051b7c0040000000001464a2005168fa047e4f68c80299e8b00a4793e034928f2be0170df9005b884e0368cc5ce60160698805747b003461842c401549d80054f2b4030000000001505ce0053f41a0300000000014b8fc805298b203000000000149cc48052490e037e4f68c8029ec7880a5ad26024928f2be01738b7805c31fc0268cc5ce60162f640057e94e02461842c4015713d80558fe602000000000152cb280548f6a0200000000014df4f805331700200000000014c2e20052e136027e4f68c802a06b400a614cc014928f2be017471b005c6b1a0168cc5ce60163d1f80581fb601461842c40157e808055c4d0010000000001539ca8054c3b20100000000014ec36805364da0100000000014cfb70053146e017e4f68c802a638c00a783a6004928f2be0177a08005d35420068cc5ce60166dba0058e04400461842c4015ad710056801a0000000000015682100557cbe000000000001519df80541ad60000000000014fd208053c9b400
def c257_188369 : ℕ := 0x181a80005f2ed7f0000000000181ac0005f2cd7e0000000000181b08005f2a97d0000000000181b88005f26d7c0000000000181b90005f2697b0000000000181ba0005f2617a0000000000181c00005f231790000000000181c30005f219780000000000181c50005f209770000000000181c68005f1fd760000000000181c80005f1f5750000000000181d28005f1a1740000000000181d70005f17d730000000000181dc8005f155720000000000181de0005f149710000000000181df8005f13d700000000000181e08005f1356f0000000000181e20005f1296e0000000000181e70005f1116d0000000000181e80005f1196c0000000000181ee8005f1496b0000000000181f00005f1556a0000000000181f18005f161690000000000181fb0005f1ad680000000000182058005f1fd6700000000001820c8005f231660000000000182108005f251650000000000182158005f2796400000000001821b8005f2a96300000000001821d0005f2b1620000000000182260005ef19610000000000182370005ee956000000000001823d8005ee655f0000000000182450005ee295e0000000000182490005ee0d5d0000000000182530005edbd5c0000000000182538005edb95b0000000000182548005edb15a00000000001825b0005ed81590000000000182640005ed39580000000000182660005ed2d5700000000001826a8005ed095600000000001826d8005ecf1550000000000182720005eccd5400000000001827a0005ec915300000000001827b8005ec85520000000000182810005ec5d510000000000182828005ec51500000000000182838005ec494f0000000000182870005ec2d4e00000000001828a0005ec154d0000000000182920005ebd94c0000000000182948005ebc54b0000000000182980005eba94a00000000001829b0005eb954900000000001829e8005eb79480000000000182a40005eb4d470000000000182a80005eb31460000000000182a90005eb29450000000000182b78005eab9440000000000182b90005eaad430000000000182ba0005eaa5420000000000182bd8005ea89410000000000182c10005ea71400000000000182c98005ea2d3f0000000000182cd8005ea113e0000000000182cf0005ea053d0000000000182d00005e9fd3c0000000000182d70005e9c93b0000000000182d88005e9bd3a0000000000182e00005e981390000000000182e10005e979380000000000182e68005e951370000000000182ec8005e921360000000000182f10005e901350000000000182f48005e8e5340000000000182fc8005e8a9330000000000182ff8005e891320000000000183008005e889310000000000183078005e855300000000000183088005e84d2f00000000001830c0005e8312e00000000001830f0005e81d2d0000000000183180005e7d52c00000000001831a0005e7c92b00000000001831d8005e7ad2a0000000000183238005e77d290000000000183258005e771280000000000183298005e7512700000000001832d0005e735260000000000183300005e721250000000000183398005e6d92400000000001833b8005e6c92300000000001833d0005e6bd2200000000001833e8005e6b1210000000000183410005e69d200000000000183468005e6751f0000000000183490005e6611e0000000000183548005e6091d00000000001835e0005e6131c00000000001835f0005e61b1b00000000001836f0005e6931a0000000000183740005e6bb190000000000183770005e6cf180000000000183788005e6db1700000000001837a8005e6eb1600000000001837c0005e6f7150000000000183868005e7471400000000001838c0005e76f130000000000183900005e78f120000000000183940005e7ad1100000000001839c0005e3ed1000000000001839d0005e3e50f00000000001839e8005e3d90e0000000000183a50005e3a90d0000000000183a58005e3a50c0000000000183ad0005e36d0b0000000000183b38005e3390a0000000000183bc8005e2f5090000000000183bd0005e2f1080000000000183c00005e2dd070000000000183c48005e2b9060000000000183c60005e2ad050000000000183c80005e2a1040000000000183cb8005e285030000000000183cf8005e265020000000000183d48005e241010000000000183dd0005e201000000000000183df8005e1ecff0000000000183e20005e1dcfe0000000000183e38005e1d0fd0000000000183e50005e1c4fc0000000000183ef8005e174fb0000000000183f50005e14cfa0000000000183f78005e138f90000000000183ff8005e0fcf80000000000184018005e0ecf70000000000184050005e0d4f60000000000184060005e0ccf500000000001840d0005e098f400000000001840e0005e090f30000000000184150005e05cf20000000000184160005e054f10000000000184178005e048f00000000000184198005e038ef00000000001841c0005e024ee0000000000184240005dfe8ed0000000000184250005dfe4ec00000000001842e0005dfa0eb0000000000184430005df00ea0000000000184450005def4e900000000001844d0005deb8e800000000001844e0005deb0e70000000000184530005de88e60000000000184548005de80e50000000000184550005de7ce40000000000184578005de68e30000000000184630005de10e20000000000184648005de08e10000000000184698005dde0e000000000001846b8005ddd4df00000000001846c8005ddccde0000000000184760005dd84dd0000000000184778005dd78dc00000000001847b8005dd5cdb0000000000184818005dd2cda0000000000184860005dd0cd900000000001848b8005dce4d800000000001848e0005dcd0d700000000001848f8005dcc4d600000000001849b8005dc6cd500000000001849d0005dc60d400000000001849e0005dc58d30000000000184a00005dc4cd20000000000184a20005dc3cd10000000000184a60005dc1cd00000000000184a80005dc10cf0000000000184b00005dbd4ce0000000000184b20005dbc4cd0000000000184b68005dba4cc0000000000184bd0005db74cb0000000000184c40005db40ca0000000000184c50005db38c90000000000184d58005dabcc80000000000184d68005dab4c70000000000184d80005daacc60000000000184de8005dadcc50000000000184e40005db04c40000000000184e70005db18c30000000000184ed0005db48c20000000000184ee0005db4cc10000000000184f60005db88c00000000000184f88005db9cbf0000000000184fa8005dbacbe0000000000184fd8005dbc0bd0000000000185008005dbd8bc0000000000185030005dbe8bb0000000000185060005dc00ba00000000001850e0005dc3cb90000000000185158005dc76b800000000001851b0005d8b8b700000000001851f8005d898b60000000000185268005d864b50000000000185278005d85cb400000000001852b8005d840b300000000001852e0005d82cb200000000001852e8005d828b10000000000185318005d814b00000000000185380005d7e4af0000000000185398005d7d8ae00000000001853b8005d7c8ad00000000001853d0005d7bcac00000000001853e8005d7b4ab00000000001853f0005d7b0aa0000000000185480005d76ca900000000001855c0005d6d8a80000000000185670005d688a70000000000185678005d684a60000000000185748005d624a50000000000185780005d60ca400000000001857a8005d5f8a30000000000185850005d5aca20000000000185898005d58ca10000000000185918005d550a00000000000185930005d5449f0000000000185970005d5289e0000000000185980005d5209d00000000001859d8005d4f89c0000000000185a00005d4e49b0000000000185a90005d4a49a0000000000185ae0005d480990000000000185af8005d474980000000000185b10005d468970000000000185b90005d42c960000000000185d00005d384950000000000185d10005d37c940000000000185d68005d354930000000000185e50005d2ec920000000000185e70005d2dc910000000000185e90005d2d0900000000000185ed0005d2b08f0000000000185f10005d2948e0000000000185f28005d2888d0000000000185f38005d2808c0000000000185f78005d2648b0000000000185f90005d2588a0000000000185fa8005d250890000000000185fc0005d244880000000000186060005d1fc870000000000186080005d1ec8600000000001860a8005d1d8850000000000186130005d19c840000000000186138005d198830000000000186160005d184820000000000186188005d1748100000000001861d0005d154800000000000186228005d12c7f0000000000186240005d1207e00000000001862a8005d0f07d00000000001862b8005d0e87c00000000001862c0005d0e47b00000000001862d8005d0dc7a0000000000186358005d0a0790000000000186398005d0847800000000001863b0005d0787700000000001863f8005d0587600000000001865a8005cf947500000000001865c0005cf88740000000000186608005cf68730000000000186658005cf50720000000000186688005cf687100000000001866d8005cf8c700000000000186750005cfc06f0000000000186798005cfe06e00000000001867d0005cffc6d0000000000186868005d0406c0000000000186880005d04c6b0000000000186920005d0946a00000000001869f8005d0f4690000000000186a28005d10c680000000000186b08005d172670000000000186b18005d17a660000000000186ba0005d1b6650000000000186cc8005d23a640000000000186ce8005d24a630000000000186d00005d256620000000000186d20005d262610000000000186d48005d276600000000000186d98005d29a5f0000000000186da0005d29e5e0000000000186df0005d2c45d0000000000186e38005d2e45c0000000000186eb0005d3185b0000000000186ed8005d32c5a0000000000186100005d350590000000000186130005d35c580000000000186268005d3a4570000000000186308005d3ca560000000000186318005d3ce550000000000186418005d40a540000000000186470005d41e5300000000001864e8005d43a520000000000186540005d44e5100000000001865f0005d476500000000000186678005d4984f0000000000186848005d5044e0000000000186930005d53a4d0000000000186950005d5424c00000000001869c8005d55e4b0000000000186a00005d56a4a0000000000186a50005d57e490000000000186b20005d5ae480000000000186b88005d5c6470000000000186c28005d5ec460000000000186c58005d5f8450000000000186cd8005d614440000000000186d60005d634430000000000186dd8005d650420000000000186e10005d65c410000000000186e40005d66a400000000000186e68005d6723f0000000000186f38005d6a23e0000000000186f48005d6a63d0000000000186f68005d6ae3c0000000000187048005d6e23b00000000001870e8005d7083a0000000000187150005d720390000000000187220005d750380000000000187248005d7583700000000001872b0005d7723600000000001873b0005d7ae350000000000187568005d814340000000000187588005d81c330000000000187600005d838320000000000187658005d84e310000000000187690005d85a300000000000187760005d88a2f00000000001877c8005d8a22e0000000000187868005d8c82d0000000000187910005d8f02c0000000000187968005d9042b00000000001879d8005d91c2a0000000000187be0005d998290000000000187cb0005d9c8280000000000187d88005d9fa270000000000187d98005d9fe260000000000187e30005da22250000000000187e78005da44240000000000187ef0005da78230000000000187f00005da80220000000000187f60005daaa210000000000187f78005dab6200000000000188080005db2c1f0000000000188098005db381e00000000001880b8005db461d00000000001880f0005db621c0000000000188120005db761b0000000000188138005db821a0000000000188218005dbe6190000000000188248005dbfe180000000000188288005dc1a1700000000001882f8005dc4c160000000000188328005dc60150000000000188358005dc78140000000000188398005dc961300000000001883b8005dca21200000000001883e0005dcb6110000000000188450005dce8100000000000188518005dd420f0000000000188530005dd4e0e00000000001885a0005dd800d00000000001885e8005dda20c0000000000188670005ddde0b0000000000188688005ddec0a00000000001886b0005ddfc090000000000188750005de46080000000000188780005de5a0700000000001887c0005de78060000000000188808005de98050000000000188828005dea4040000000000188880005dece0300000000001888b0005dee2020000000000188900005df08010000000000188958005df3200
def tickets257_117203 : ℕ := 0xbf8004437a000bf000443a2000bf0004431e000be800443c6000be0004436e006bd000443a203abc800443b6000bc0004444a000bc000443c6000bb800443d203cbb0004447a000ba80044416032ba0004444a000b98004444a000b9000444d6000b90004444a000b880044546000b80004457e002b7800445a6000b68004457e000b60004462a000b6000445a6000b5800445be046b4000446de000b38004470e000b30004474a000b1800447ce000b180044722014b08004479a03caf800447da000af000448ee000ae800448ee00cae8004485a000ae00044866054ad80044936000ad0004493600aac80044936006ac00044942054ab8004497203ca9800449de042a9000449ea03ca880044aaa000a800044a56006a780044a92048a700044aaa03ca680044b72000a680044aee000a580044bfa000a500044c1a000a480044c8a000a400044cba000a400044c36000a380044cba000a380044c36000a280044d16000a200044d62000a200044cda000a180044d62006a100044d16000a080044dbe0009f80044d6e0069f00044e220069e80044dbe0389e00044dbe0009d80044eca0009d00044eca0009c80044eca0009c00044eca0009b80044f1e0009b00044f4e0009b00044eca0009a00044f920009980044ff6000990004500e000988004500e0009800044f9e00697800450aa0009780044ff600097000450aa00696800450aa006960004505203c958004510600095000450aa00694000450b600093800451b200092800451b2000920004525a006918004528a000910004528a000908004522604290000453020008f800452c60008f000452da0008e0004531a03c8d800453d60008d0004540a0008c000453d603c89800455d2000890004562600088800456ce0008800045626054878004569a03c870004569e00086800456e200085000457b2000848004571205083800457b203c8300045842000818004584204081000458c200080800458ea0007f800459920007f0004599e00a7e8004599e0007e000459be0087d800459da0007c800459920007c0004599e0427b8004599e0187900045b8a00a7880045b4e0007800045bea0007780045c260007680045ce60067600045c760427580045cb60007500045cf20007400045dae0007300045e420007280045e420007280045d9a0007100045e920007080045e120006f80045e4203c6e00045f320006d00045f6e0006a00045fc203a690004607600068000460d600067800460d6000670004611e000668004612a00065800461d2000658004611e01865000461d2000650004612a00064800461f2000638004619e056628004627a000620004627a000608004636a0006000046402000600004637e0005e8004640e0005d800464a20185d000464fe0005c000465920005b000465920005780046742000570004675600056800467860005580046786000548004682e00252800468e202a50800469ea0264f80046a360004f00046a8a0004e00046af60004d80046af60004d00046af60004c80046b620004c00046b8e0004b00046b9e02a4a80046bee0024a00046be60004800046c8e0004680046d4e0004600046d5a0004380046de60004300046e320004200046ee60004100046ee60164080046f120123f0004701e0243d800470d20003d0004710e0043b8004711a0003b000471c20043a800471ca006388004725a00038000472ba00037800472e200037000472ba014360004733e000358004730e000350004734a000340004734a000338004743a00032000474b200031800474e2018310004751e0002f000475fa0282e000476c20002d000476f60002c800476f20002c0004770a0262b8004779e0002b0004779e0182a800477aa01229000478a200028000478ae01827000479060282680047956000260004799e0002500047a3e0182480047ab20002400047a9e0282380047b060002300047b060182100047c420002080047c5a0002000047c420001e00047d220121d80047d460001d00047d8202a1c00047e120001b00047eba0061a80047f320001a00047f320181880048002000168004805e000160004807a000148004813a00414000480fe000138004813a00013000481d200012800481ee0001200048236004110004827a000108004829600010000482a20000f8004827a0000c800483c202809000485ce000080004860a00007800485c2000070004866e000060004871e0000580048766000050004879a000038004884a000030004887200002000488ba000010004897a00000800489aa000000004896e000
def tickets257_68743 : ℕ := 0x660016730200066001671d60006580167e760066500168b8a000648016914a0006400169a6601c638016a386006630016ab0a01c628016b51a006620016c442010620016c35e000618016ce6e004618016cd7e000610016e6f200060001701860005f001739420105e801745a20165d801765ae0085d801764b20065c801780960065c0017a1520185b8017a4f60185b0017bb220025a8017c08601a5a8017bf960005a0017cd9e00a598017e1120005900180b7e0045900180a820005880180f4600c580018151a0045800181402000578018281600a57001831b200457001830b600056801837820105600183f5200655801848e60005500184eca0005500184d660285480185c62006540018662601053801868120065300187fbe0105300187eb200052001889b600e5180188fae00a51001897a600a510018968e000508018a192006508018a082000500018a3a60044f8018ac8a0004f0018c5d200a4e8018cbde0004e8018cad20004e0018e45e0064e0018e33e0004d0018f2de0004d0018f19a0004c8018ff160004c0019034200c4c001902220004b80191c260144a8019572200a49801961f60004900197b9600e480019b1f6008478019bce2006478019bbba000470019d312000468019e4d200044801a21aa00244001a2f5a00043801a386a00043001a463a00c43001a449600042801a5af200042001a61ee00641801a89a600c41001a8bfe00c3f001ab2fe0003e801aeec20303e001afaee00039801bafca00038801bd8e200037001c05ee00036001c35e600035801c404a03235001c5e6600033801ca04200033001ca30200032801cbc0a00032001cca0600430801d10da0002e801d89660002e001d95420002d801dd12e0002d001de3660002d001de1ae03c2c001df7760022b801e0f860002a801e365e0002a801e351a0022a001e559a00029001e7b6e00429001e79b200028001e9cb200027801ebb5e00027801eba0a00027001edbb600426801eef6e00026801eedfe00026001f1d5600026001f1c0e00025801f3eb200625801f3d4a00025001f4f4a00024001f639a00023801fa43a00023801fa2d200023001fd7fa01a2280200caa000220020337e0162200203222000220020319e00021802053ba014218020525e000210020573e01a208020697200020002082b600c200020815a00020002080c60001f802089fa01e1f8020889e0001f00208dd20001e8020aeb60081e0020e6160101d8020fc860181d002102ae0001c8021317200e1c80212ff60041c0021353e0001c002133ca0001b80216ade01a1b802169620001b802168ce0001b002182420061b002180020001a8021a90601e1a0021d8520181a0021d62e00019802212060001900224f560021880229b0e004180022c0b2000178023154e00c17002322160001700231fca0001680234d420001680234ad20001600235876000158023701600c1580236dbe000150023979e000148023b21a00a140023e7a2004140023e5ca000140023e53e000138024074200013802404ae0001280241dea000118024ab2e000118024aa7a0141080252b0e0141000253a4a00210002539960000f0025662a0000f0025656a0000c8026240e0000a802695a20000980270f82000078027eb0a0000700284002000050028dcc6000050028dbfa000048028ee92000048028edae000040028f996000038028ff7e0000300293552000020029ecba00000802a914200000002adfc600000002adefa000
def c313_3137 : ℕ := 0x83200001ed04600000000000083a00001eb44500000000000083d00001ea84400000000000083f80001ea04300000000000084080001e9c4200000000000084600001e884100000000000085080001e644000000000000085f80001e303f00000000000086580001e1c3e00000000000086900001e103d00000000000087100001df43c00000000000087780001de03b00000000000088380001db83a00000000000088700001dac3900000000000088980001da43800000000000089280001db63700000000000089880001dca3600000000000089a00001dce350000000000008ac00001e08340000000000008b000001e14330000000000008b400001e22320000000000008b900001e32310000000000008bf80001e48300000000000008c800001e622f0000000000008d580001e8e2e0000000000008de80001c982d0000000000008e500001c782c0000000000008e700001c6c2b0000000000008ec80001c502a0000000000008ef00001c44290000000000008f080001c3c280000000000008f300001c30270000000000008f900001c14260000000000008fd00001c002500000000000090700001bd02400000000000090780001bcc2300000000000090c00001bb82200000000000090f80001ba82100000000000091200001b9c2000000000000091380001b941f00000000000091480001b901e00000000000091900001b7c1d00000000000092100001b581c00000000000092f80001b481b00000000000093100001b501a00000000000093400001b5c1900000000000093780001b6c1800000000000093f80001b8e1700000000000094900001bb81600000000000094c00001bc41500000000000095480001bec1400000000000095c80001c0e1300000000000096400001c2e1200000000000096a00001a281100000000000096c00001a201000000000000097380001a040f000000000000976800019f80e000000000000978800019f00d00000000000097c000019e40c00000000000097f000019d80b000000000000999800019780a00000000000099b000019740900000000000099d0000196c080000000000009ab0000193c070000000000009b200001924060000000000009b700001928050000000000009ba80001934040000000000009c480001954030000000000009cf8000197a020000000000009d08000197e010000000000009e4000019be00
def m263_18637 : ℕ := 0x33d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3d67acf59eb3c676ce99cb3866ecd99ab34666cc998b3065ecb996b2c656ca994b2864ec9992b24646c8990b2063ec798eb1c636c698cb1862ec598ab14626c4988b1061ec3986b0c616c2984b0860ec1982b04606c0980b005febf97eafc5f6be97caf85eebd97aaf45e6bc978af05debb976aec5d6ba974ae85ceb9972ae45c6b8970ae05beb796eadc5b6b696cad85aeb596aad45a6b4968ad059eb3966acc596b2964ac858eb1962ac4586b0960ac057eaf95eabc576ae95cab856ead95aab4566ac958ab055eab956aac556aa954aa854ea9952aa4546a8950aa053ca714d29852ca514929051ca314528850ca11412804fc9f13d2784ec9d1392704dc9b1352684cc991312604be9792ea5c4b69692ca584ae9592aa544a694928a5049e93926a4c49692924a4848e91922a4448690920a4047e8f91ea3c4768e91ca3846e8d91aa344668c918a3045e8b916a2c4568a914a2844e89912a2444688910a2043a8690ba1442283905a0840a808ff9fc3f27d8f99f03da7a8f39e43c2778ed9d83aa748e79cc392718e19c037a6e8db9b43626b8d59a834a688cf99c332658c999031a628c39843025f8bd9782ea5c8b796c2d2598b19602ba568ab9542a2538a594828a5089f93c2724d89993025a4a8939242424788d91822a4488790c212418819001fa3e87b8f41e23b8758e81ca3886f8dc1b2358698d019a328638c41822f85d8b816a2c8578ac152298518a013a2684b8941222384588810a2083f87c0f21d8398700da1a8338640c21782d8580aa1482784c0921182184007c0f01d03806c0d01903005c0b01502804c0901102003c0700d01802c0500901001c0300500800c01001000
def c257_65789 : ℕ := 0x65dc9ae60c145f2830243a20168cc9ae60c090e882ff6f7a0168ccbae60bfdbde82fe05660168ccbae60bf815982fb31400168ccdae60becc5002f9c72c0168ccdae60be71cb02f588f00168ccf8e60bd623c02efe0a201635c5af6089abbd822645ee0165fc5af6089917b822366ba0168ccf8e6084f3e88212fd920168ccdae6084bf6482122b840168ccbae60848ae10210f06e0168ccdae60843c1b821087660168ccf8e608421d982101e5e010000000008c3c2b81f5dc86010000000007d078981f038600100000000078a41a81e23de601000000000788a8d01e223a40145e762e410466ea040e8e420044b762e4103a3908405661000420762e4101598403fc3ddc007ddeace20ff0f7703f008440076eeace20fc021103ecfade0066dc9ae60da6ead0366ad4e0068cc9ae60d9ab53836092800068ccbae60d824a0035a77b40068ccdae60d69ded03545ce80068ccf8e60d5173a03514f820068ccf8e60d453e0834e421c0065fc5af60962cae0254b6bc0068ccf8e609230b28247e0200068ccdae6091f8080246fd760068ccbae6091bf5d8244c6ce0068ccdae609131b3824455780068ccf8e6091155e0243e424000000000008c530e021d98f6000000000008734a88215f5fe0043d868da0845b1602115004007c7e8b080858baa020cff08007c7ec5080833fc2020acaa60066dcbae6082adeb820ab3e20068ccbae6082acf8820ab0160068ccdae6082ac05820aa4b40068ccf8e6082a92d020a9d1e000000000008289df0209e6fa007c7ec508082b2a982098be80000000000082236a820834a0000000000008207d80208184a00
def m257_181927 : ℕ := 0x3005fcbf17d2f85ecbd1792f05dcbb1752e85ccb91712e05bcb716d2d85acb51692d059cb31652c858cb11612c057caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412804fc9f13d2784ec9d1392704dc9b1352684cc991312604bc9712d2584ac9512925049c9312524848c9112124047c8f11d23846c8d11923045c8b11522844c8911122043c8710d21842c8510921041c8310520840c811012003fc7f0fd1f83ec7d0f91f03dc7b0f51e83cc790f11e03bc770ed1d83ac750e91d039c730e51c838c710e11c037c6f0dd1b836c6d0d91b035c6b0d51a834c690d11a033c670cd19832c650c919031c630c518830c610c11802fc5f0bd1782ec5d0b91702dc5b0b51682cc590b11602bc570ad1582ac550a915029c530a514828c510a114027c4f09d13826c4d09913025c4b09512824c4909112023c4708d11822c4508911021c4308510820c410811001fc3f07d0f81ec3d0790f01dc3b0750e81cc390710e01bc3706d0d81ac350690d019c330650c818c310610c017c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410800fc1f03d0780ec1d0390700dc1b0350680cc190310600bc1702d0580ac1502905009c1302504808c1102104007c0f01d03806c0d01903005c0b01502804c0901102003c0700d01802c0500901001c0300500800c01001000
def c349_1303 : ℕ := 0x8a9000017be210000000000008c3000017fc200000000000008d8000018301f0000000000008e8800018561e0000000000008f3800018701d0000000000008f90000187e1c000000000000915800018c21b00000000000093f000015341a00000000000094b0000154a19000000000000970800015901800000000000098a800015c01700000000000099e000015e4160000000000009ab800015fe150000000000009c00000162414000000000000a07800016a813000000000000a5c8000175412000000000000a6f8000178211000000000000a7c800017a010000000000000a83000017b00f000000000000a90000017d00e000000000000ae3800018980d000000000000afa000018cc0c000000000000b10800019040b000000000000b2f8000194e0a000000000000b480000198809000000000000b60800019c208000000000000b71800019ea07000000000000bae80001a7e06000000000000bdc80001aec05000000000000c5e80001c2404000000000000c7f00001c7003000000000000da900001f3a02000000000000e008000200a01000000000000e1e8000205400
def c269_5387 : ℕ := 0x12a070004579a0b4b39189a001992e800632520a000000000012fbd80046cda0a4b39189a0019d2e800641d0090000000000132af000477cc0959a9deba00167e780058c540800000000001631500052bda0859aa50ba001756a8005be5607000000000016f9580055a5c0756aa62b4001998e000658620659aa8aba00183f10005fe7a06000000000017d0700058c5e0656aa62b4001d71300074cb40559aafcba001b8dd8006dbaa0549284ebe001af1f0006a51805000000000019c9b0006302a0556aa28b4001e1a300076ed20459aafcba001c1048006f83604492878be001b7220006bee00400000000001a2600006464a0456aa28b4001ef8e0007a5ca0359aafcba001cdf900072bae03492878be001c3cb8006f0a80300000000001ae6d000674800300000000001ded980072e380200000000001f73280078b9a017fef6ca6003febf800fc5fa000000000000212370007f33800
def c293_2027 : ℕ := 0x448836ae0064515001861ae014927febe0048676801193de014928c2be00464f780113a8c01698c34cc003defb000f5a6e016dcc06a6003dc30800f5a6e014928c2be003c5dc000f0c4601492860be003c311800f011a014927febe003c046800ef05c01492860be003bc17000eeac6014928c2be003bab1800ee53201000000000039d62800e6d2a014927febe006546f8018dda800492860be006376a00186992004928c2be0061a648017bb720044776ca800523b6801454d0004928c2be00515340014294800492860be0050a5200141ac4004927febe00506b10013ef3c00492860be004fbcf0013e0ba004928c2be004f82e8013d238005e7a42aa004f48e0013a6ae0000000000004b1718012bae200
def m103_3557 : ℕ := 0xb01602c0580b01602c0580b01602c0580b01602c0580b01602c0580b01602c0580b01602c0580b01602c0580b01602c0580b01602c0580b01602c0580b01602c0580b01602c0580b01602c0580b01602c0580b01602c0580b01602c0580b01602c0580b01602c0580b01602c0580b01602c0580b01602c0580b01602c0580b01602c0580b01602c0580b01602c0580b01602c0580b01602c0580b01602c0580b01602c0580b01602c0580b01602c0560a81482804e098128240460881082003e0780e81c0360680c81802e0580a8140260480881001e0380680c0160280480800e0180280400600800800
def c397_719 : ℕ := 0x57daecda0c5bc1a0316a5bc0057dadeda0c5a96f03165b120057daceda0c596c48315c5ba0057dac0da0c5716e8314e5ba0057dadeda0c5396e83149b0e0057daecda0c526c3831450620041e82ade0beceb682faf02e0041e804de0bebc0b82fa102c0041e82ade0be840b02f9ead800560ab2da0bd215e02f460220057dab2da0bd180882f3cacc0057daecda0bcf2b302f3a5760041e7f2de0bc20b102efed6e00000000000b9315582e496c600000000000b91eb582e4761a00
def c283_2713 : ℕ := 0x603a849400138cb800439c4035bda36ac000dd0780035b6a0372cdc0b0000d3530003463c0300000000000cee98002ffa60356aa62b4001205f80047cae0247b886b60011df800046e420256aa62b40010bf080042af4020000000000117f580040bb40259aa50ba00157a58005471a010000000000154b60004f4ea0172cdc0b0001bacc8006d01e006d3c90bc00189b98006195c000000000000188080005b3d400
def tickets97_9277 : ℕ := 0x28015b5ca13c028015b362036020018863213e02001883f60c402001880c204a01801979aa024018019770210e018019752e064018019719202e010021fb4a22a010021f8c60d8010021f45e000010021f0be072008027080e1b200802702e6240008026f6d20c400002ade8203c00002adbda10000002ada8a05e00002ad93606800002ad3ba25800002ac4ba10a
def m347_1933 : ℕ := 0x1202404809012024048090120240480901202404808e118228440861082084007e0f81e83c0760e81c83806e0d81a8340660c81883005e0b81682c0560a81482804e098128240460881082003e0780e81c0360680c81802e0580a8140260480881001e0380680c0160280480800e0180280400600800800
def tickets263_9613 : ℕ := 0x1802e195a07801802e183a04e01802e0fee06001802e0c3a07e01802e013600401003b952e02a01003b939e08401003b8f8e08401003b8c0a00001003b8a0601c00804b7a7a0ba00804b734e05400804b6dde006000059d6e6000
def tickets97_10253 : ℕ := 0x2780018aa20002700018d2e0002680018f7a000250001970e0002400019d920002380019f6a0000a800247960000880025e0a000070002697e000058002792600005000287c20000480028dd2000030002a52a000
def tickets103_1933 : ℕ := 0xf00001c6a0000e00001d1e0000d80001d2a0000b80001e860000a80001f760000a00001fa200007800021460000500002342000
def m367_1213 : ℕ := 0x128240460881082003e0780e81c0360680c81802e0580a8140260480881001e0380680c0160280480800e0180280400600800800
def tickets359_977 : ℕ := 0x400002dc200002800036ca000020000391a0000180003ad2000010000409a0000080004942000
def tickets349_997 : ℕ := 0x2000066f200a0180007cca000010000899200000800093c2006000000beee004
def tickets373_839 : ℕ := 0x200006fe6004018000794e0000100007e76006000000d4ce00e
def m349_1129 : ℕ := 0x1702c0540a0130240440800f01c0340600a00c01001000
def tickets277_3389 : ℕ := 0x100073c160060080083f7a02600000e3d9a024
def tickets313_1409 : ℕ := 0x7cefa078000007cbfe024000007c856018
def tickets383_773 : ℕ := 0x619fa06400000617aa014
def m373_877 : ℕ := 0x200380600a01001800
def m283_2713 : ℕ := 0xd01201401800
def tickets383_853 : ℕ := 0x3dc6000
def m349_977 : ℕ := 0x1401800
def m97_9227 : ℕ := 0x12800

end Zed12.Roll

