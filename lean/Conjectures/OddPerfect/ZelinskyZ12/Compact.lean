import Conjectures.OddPerfect.ZelinskyZ12.Factors

-- SPDX-License-Identifier: Apache-2.0

namespace Zed12.Compact

open Zed08

noncomputable section

/- Compressed hints. Guess the divisor from its quotient by 420 using
   products of symmetric pairs. If several candidates divide the input,
   try them in increasing order. Every guess still faces the same checks. -/
def search (n a : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
    (fun _ next j => tryLow n (Nat.add a j) (next (Nat.add j 1)))

def trialProduct (sq : Nat) : Nat :=
  (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.sub sq 1)
    (Nat.mul (Nat.sub sq 121)
    (Nat.sub sq 169)))
    (Nat.mul (Nat.sub sq 289)
    (Nat.mul (Nat.sub sq 361)
    (Nat.sub sq 529))))
    (Nat.mul (Nat.mul (Nat.sub sq 841)
    (Nat.mul (Nat.sub sq 961)
    (Nat.sub sq 1369)))
    (Nat.mul (Nat.sub sq 1681)
    (Nat.mul (Nat.sub sq 1849)
    (Nat.sub sq 2209)))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.sub sq 2809)
    (Nat.mul (Nat.sub sq 3481)
    (Nat.sub sq 3721)))
    (Nat.mul (Nat.sub sq 4489)
    (Nat.mul (Nat.sub sq 5041)
    (Nat.sub sq 5329))))
    (Nat.mul (Nat.mul (Nat.sub sq 6241)
    (Nat.mul (Nat.sub sq 6889)
    (Nat.sub sq 7921)))
    (Nat.mul (Nat.sub sq 9409)
    (Nat.mul (Nat.sub sq 10201)
    (Nat.sub sq 10609))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.sub sq 11449)
    (Nat.mul (Nat.sub sq 11881)
    (Nat.sub sq 12769)))
    (Nat.mul (Nat.sub sq 14641)
    (Nat.mul (Nat.sub sq 16129)
    (Nat.sub sq 17161))))
    (Nat.mul (Nat.mul (Nat.sub sq 18769)
    (Nat.mul (Nat.sub sq 19321)
    (Nat.sub sq 20449)))
    (Nat.mul (Nat.sub sq 22201)
    (Nat.mul (Nat.sub sq 22801)
    (Nat.sub sq 24649)))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.sub sq 26569)
    (Nat.mul (Nat.sub sq 27889)
    (Nat.sub sq 28561)))
    (Nat.mul (Nat.sub sq 29929)
    (Nat.mul (Nat.sub sq 32041)
    (Nat.sub sq 32761))))
    (Nat.mul (Nat.mul (Nat.sub sq 34969)
    (Nat.mul (Nat.sub sq 36481)
    (Nat.sub sq 37249)))
    (Nat.mul (Nat.sub sq 38809)
    (Nat.mul (Nat.sub sq 39601)
    (Nat.sub sq 43681)))))))

def guessHigh (n a : Nat) : Nat :=
  let t := Nat.add a 210
  let g := Nat.gcd n (trialProduct (Nat.mul t t))
  cond (Nat.ble g (Nat.add a 420)) g (search n a 420 1)

def sizeField (c : Nat) := Nat.land (Nat.shiftRight c 1) 31

def header (c : Nat) := cond (Nat.beq (sizeField c) 31) 10 6

def fieldBits (c : Nat) :=
  cond (Nat.beq (sizeField c) 31)
    (Nat.add 42 (Nat.land (Nat.shiftRight c 6) 15))
    (Nat.add 11 (sizeField c))

def takeHigh (n c : Nat) : Nat :=
  cond (Bool.or (Nat.ble n 1099511627776) (Nat.beq (Nat.land c 1) 0))
    n
    (let b := Nat.shiftLeft 1 (fieldBits c)
     guessHigh n (Nat.mul 420 (Nat.add b (Nat.land (Nat.shiftRight c (header c)) (Nat.sub b 1)))))

def skipHigh (n c : Nat) : Nat :=
  cond (Nat.ble n 1099511627776) c
    (Nat.shiftRight c (cond (Nat.beq (Nat.land c 1) 0) 1 (Nat.add (header c) (fieldBits c))))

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

def quick (n : ℕ) : Bool :=
  Bool.and (Nat.ble 2 n)
    (cond (Nat.ble n 16) (Nat.beq (Nat.gcd n (intervalProduct 2 0)) 1 || Nat.ble n 3)
      (cond (Nat.ble n 256) (Nat.beq (Nat.gcd n trial4) 1)
        (cond (Nat.ble n 4096) (Nat.beq (Nat.gcd n bulk6) 1)
          (cond (Nat.ble n 1048576) (Nat.beq (Nat.gcd n bulk10) 1)
            (cond (Nat.ble n 4294967296) (Nat.beq (Nat.gcd n bulk16) 1)
              (cond (Nat.ble n 17179869184) (Nat.beq (Nat.gcd n bulk17) 1)
                (Bool.and (Nat.ble n 1099511627776) (Nat.beq (Nat.gcd n bulk20) 1))))))))

theorem quick_spec {n : ℕ} (h : quick n = true) : Nat.Prime n := by
  rw [quick, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨hn, h⟩ := h
  simp only [Bool.cond_eq_ite, Nat.ble_eq] at h
  split_ifs at h with h₁ h₂ h₃ h₄ h₅ h₆
  · rw [Bool.or_eq_true, Nat.ble_eq] at h
    rcases h with hg | ht
    · exact gcdSmall_sound (k := 2) hn h₁ hg
    · rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl
      · exact Nat.prime_two
      · exact Nat.prime_three
  · exact primeByCover covers4 hn h₂ h
  · exact primeByCover covers6 hn h₃ h
  · exact primeByCover covers10 hn h₄ h
  · exact primeByCover covers16 hn h₅ h
  · exact primeByCover covers17 hn h₆ h
  · rw [Bool.and_eq_true, Nat.ble_eq] at h
    exact primeByCover covers20 hn h.1 h.2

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
  let usePart := Nat.ble n (Nat.mul r r)
  tryOrder pc n (cond usePart 2 (witness c)) r (cond usePart 1 l) k
    (cond usePart c (tailCode c))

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

theorem deep_spec {a b q A C depth x c : ℕ} (hx : x % 30 = 0)
    (h : deep a b q A C depth x c = true) :
    ClearBlock a b q A C x (x+30*2^depth) := by
  have ht := testResult (traverse_spec (len := 30)
    (six_spec (checkY_spec a b q A C)) depth x) h
  intro y hl hh hy
  exact (apply_six ht hx hl hh hy.2.1 (by have := hy.1; omega) hy.2.2.1) hy


/- A packed stream carries 32 independent certificates. Its directory
   consists of offsets in bits. The offsets select untrusted hints only.
   The arithmetic coverage of the 32 intervals is independent of them. -/
def offset (c i : ℕ) := Nat.land (Nat.shiftRight c (Nat.mul 16 i)) 65535

def segment (c i : ℕ) :=
  let l := offset c i
  let r := offset c (Nat.add i 1)
  Nat.land (Nat.shiftRight c l) (Nat.sub (Nat.shiftLeft 1 (Nat.sub r l)) 1)

def batch (x c : ℕ) : ℕ → Prop :=
  Nat.rec (motive := fun _ => Prop) True (fun i prev =>
    prev ∧ fermat 5 (Nat.add x (Nat.mul 960 i)) (segment c i) = true)

theorem batch_spec {x c : ℕ} (hx : x % 30 = 0) {n : ℕ} (hc : batch x c n) :
    ClearBlock 17 257 65537 4294967295 4294967296 x (x+960*n) := by
  induction n with
  | zero =>
    intro y h₁ h₂
    omega
  | succ n ih =>
    change batch x c n ∧ fermat 5 (x+960*n) (segment c n) = true at hc
    have hd : (x + 960*n) % 30 = 0 := by omega
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact clear_join (ih hc.1)
      (deep_spec (a := 17) (b := 257) (q := 65537) (A := 4294967295)
        (C := 4294967296) (depth := 5) hd hc.2)

theorem complete {x c : ℕ} (hx : x % 30 = 0) (hc : batch x c 32) :
    ClearBlock 17 257 65537 4294967295 4294967296 x (x+30*2^10) :=
  batch_spec hx hc

end
end Zed12.Compact
