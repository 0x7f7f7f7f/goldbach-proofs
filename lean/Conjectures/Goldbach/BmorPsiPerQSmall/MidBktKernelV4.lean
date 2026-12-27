import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M2BmorCore
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M3SplitCyclic
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M4aStage01
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M4dStage3bBatch
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.BaseChecks

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

theorem baseOk_213486 : Bmor10797aEngine.BaseBounds 213486 50688 936282 885594 :=
  Bmor10797aEngine.baseBounds_of_checkBaseFast [2, 3, 7, 13, 17, 23] 213486 50688 936282 885594 (by decide +kernel)

theorem baseOk_227766 : Bmor10797aEngine.BaseBounds 227766 53760 1001700 947940 :=
  Bmor10797aEngine.baseBounds_of_checkBaseFast [2, 3, 7, 11, 17, 29] 227766 53760 1001700 947940 (by decide +kernel)

theorem baseOk_461890 : Bmor10797aEngine.BaseBounds 461890 138240 2425740 2287500 :=
  Bmor10797aEngine.baseBounds_of_checkBaseFast [2, 5, 11, 13, 17, 19] 461890 138240 2425740 2287500 (by decide +kernel)

open Bmor10797aEngine Bmor10797aCore.Edges Bmor10797aCore.WheelSheets
open Bmor10797aCore.Stage1Bridge Bmor10797aConv

def strictB {A : Type} (x : ℕ) (f : ℕ → A) : A :=
  Bool.rec (f x) (f 0) (Nat.beq x 0)

theorem strictB_eq {A : Type} (x : ℕ) (f : ℕ → A) : strictB x f = f x := by
  unfold strictB
  cases h : Nat.beq x 0
  · rfl
  · rw [Nat.beq_eq.mp h]

def boolMergeAdd (lo hi sh : ℕ) : ℕ :=
  Bool.rec (Nat.add lo (Nat.shiftLeft hi sh)) lo (Nat.beq hi 0)

theorem boolMergeAdd_eq (lo hi sh : ℕ) :
    boolMergeAdd lo hi sh = Nat.add lo (Nat.shiftLeft hi sh) := by
  unfold boolMergeAdd
  cases h : Nat.beq hi 0
  · rfl
  · dsimp only
    rw [Nat.beq_eq.mp h]
    change lo = lo + (0 <<< sh)
    simp

def segFFast (v1 v2 v3 s n : ℕ) : ℕ :=
  strictB (Nat.shiftRight v1 (Nat.mul 8 (Nat.mod s 20677))) fun s1 =>
  strictB (Nat.shiftRight v2 (Nat.mul 8 (Nat.mod s 4199))) fun s2 =>
  strictB (Nat.shiftRight v3 (Nat.mul 8 (Nat.mod s 2310))) fun s3 =>
  strictB (Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 n)) 1) fun m =>
  Nat.land (Nat.land (Nat.land s1 s2) s3) m

private theorem portF_testBit (a p s n t : ℕ) :
    (portF a p s n).testBit t = (a.testBit (8 * (s % p) + t) && decide (t < 8 * n)) := by
  unfold portF
  change ((a &&& ((1 <<< (8 * ((s % p) + n))) - 1)) >>> (8 * (s % p))).testBit t = _
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases ht : t < 8 * n
  · have hlt : 8 * (s % p) + t < 8 * (s % p + n) := by omega
    simp [ht, hlt]
  · have hge : ¬ (8 * (s % p) + t < 8 * (s % p + n)) := by omega
    simp [ht, hge]

theorem segFFast_eq (v1 v2 v3 s n : ℕ) :
    segFFast v1 v2 v3 s n = segF v1 v2 v3 s n := by
  unfold segFFast segF
  simp only [strictB_eq]
  change (((v1 >>> (8 * (s % 20677))) &&& (v2 >>> (8 * (s % 4199))) &&& (v3 >>> (8 * (s % 2310)))) &&&
    ((1 <<< (8 * n)) - 1)) =
    ((portF v1 20677 s n &&& portF v2 4199 s n) &&& portF v3 2310 s n)
  rw [Nat.shiftLeft_eq, one_mul]
  apply Nat.eq_of_testBit_eq
  intro t
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, portF_testBit]
  cases decide (t < 8 * n) <;> simp [Bool.and_assoc]

structure PsFastEntry where
  q : ℕ
  off24 : ℕ
  w : ℕ
  m1 : ℕ
  m2 : ℕ
  m4 : ℕ
  m8 : ℕ
  m16 : ℕ
  m32 : ℕ
  m64 : ℕ
  m128 : ℕ

def mkPsFastEntry (q bg : ℕ) : PsFastEntry :=
  let w := Nat.mul 8 q
  ⟨q, Nat.mul 24 bg, w,
   Nat.sub (Nat.shiftLeft 1 w) 1,
   Nat.sub (Nat.shiftLeft 1 (Nat.mul 2 w)) 1,
   Nat.sub (Nat.shiftLeft 1 (Nat.mul 4 w)) 1,
   Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 w)) 1,
   Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 w)) 1,
   Nat.sub (Nat.shiftLeft 1 (Nat.mul 32 w)) 1,
   Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 w)) 1,
   Nat.sub (Nat.shiftLeft 1 (Nat.mul 128 w)) 1⟩

def forcePsFastEntry {A : Type} (e : PsFastEntry) (f : PsFastEntry → A) : A :=
  strictB e.q fun q =>
  strictB e.off24 fun off24 =>
  strictB e.w fun w =>
  strictB e.m1 fun m1 =>
  strictB e.m2 fun m2 =>
  strictB e.m4 fun m4 =>
  strictB e.m8 fun m8 =>
  strictB e.m16 fun m16 =>
  strictB e.m32 fun m32 =>
  strictB e.m64 fun m64 =>
  strictB e.m128 fun m128 =>
  f ⟨q, off24, w, m1, m2, m4, m8, m16, m32, m64, m128⟩

theorem forcePsFastEntry_eq {A : Type} (e : PsFastEntry) (f : PsFastEntry → A) :
    forcePsFastEntry e f = f e := by
  rcases e with ⟨q, off24, w, m1, m2, m4, m8, m16, m32, m64, m128⟩
  unfold forcePsFastEntry
  simp only [strictB_eq]

def mkPsFast (specs : List (ℕ × ℕ × ℕ)) : List PsFastEntry :=
  specs.map fun (q, bg, _) => mkPsFastEntry q bg

def forcePsFast {A : Type} : List PsFastEntry → (List PsFastEntry → A) → A
  | [], f => f []
  | e :: es, f => forcePsFastEntry e fun e' => forcePsFast es fun es' => f (e' :: es')

theorem forcePsFast_eq {A : Type} (es : List PsFastEntry) (f : List PsFastEntry → A) :
    forcePsFast es f = f es := by
  induction es generalizing f with
  | nil => rfl
  | cons e es ih =>
    unfold forcePsFast
    rw [forcePsFastEntry_eq, ih]

def foldMersenneStep (sh mask x : ℕ) : ℕ :=
  strictB (Nat.shiftRight x sh) fun hi =>
  Bool.rec (Nat.add (Nat.land x mask) hi) x (Nat.beq hi 0)

def reduceModMersenne : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, m1, x => Nat.mod x m1
  | fuel + 1, w, m1, x =>
    Bool.rec
      (strictB (Nat.add (Nat.land x m1) (Nat.shiftRight x w)) fun x' =>
       reduceModMersenne fuel w m1 x')
      (Bool.rec x 0 (Nat.beq x m1))
      (Nat.ble x m1)

def rotMersenne (w m1 sh r : ℕ) : ℕ :=
  Bool.rec
    (strictB (Nat.land (Nat.shiftLeft r sh) m1) fun lo =>
     Nat.add lo (Nat.shiftRight r (Nat.sub w sh)))
    r
    (Nat.beq sh 0 || Nat.beq r 0)

def foldCellMersenneFast (e : PsFastEntry) (s z : ℕ) : ℕ :=
  Bool.rec
    (Bool.rec
      (Bool.rec
        (let w := e.w
         strictB (foldMersenneStep (Nat.mul 128 w) e.m128 z) fun x1 =>
         strictB (foldMersenneStep (Nat.mul 64 w) e.m64 x1) fun x2 =>
         strictB (foldMersenneStep (Nat.mul 32 w) e.m32 x2) fun x3 =>
         strictB (foldMersenneStep (Nat.mul 16 w) e.m16 x3) fun x4 =>
         strictB (foldMersenneStep (Nat.mul 8 w) e.m8 x4) fun x5 =>
         strictB (foldMersenneStep (Nat.mul 4 w) e.m4 x5) fun x6 =>
         strictB (foldMersenneStep (Nat.mul 2 w) e.m2 x6) fun x7 =>
         strictB (reduceModMersenne 4 w e.m1 x7) fun r =>
         rotMersenne w e.m1 (Nat.mul 8 (Nat.mod s e.q)) r)
        (Nat.shiftLeft 1 (Nat.mul 8 (Nat.mod s e.q)))
        (Nat.beq z 1))
      0
      (Nat.beq z 0))
    (foldCellFast e.q e.m1 s z)
    (Nat.beq e.q 0)

private theorem m1_dvd_pow_mul_sub_one (w k : ℕ) :
    (2 ^ w - 1) ∣ (2 ^ (k * w) - 1) := by
  have h := Nat.sub_dvd_pow_sub_pow (2 ^ w) 1 k
  rw [← pow_mul, mul_comm w k, one_pow] at h
  exact h

private theorem land_add_shr_mod_mersenne (w k x : ℕ) (hk : 0 < k) :
    ((Nat.land x (Nat.sub (Nat.shiftLeft 1 (Nat.mul k w)) 1)) +
      (Nat.shiftRight x (Nat.mul k w))) % (2 ^ w - 1) = x % (2 ^ w - 1) := by
  have _ := hk
  change ((x &&& ((1 <<< (k * w)) - 1)) + (x >>> (k * w))) % (2 ^ w - 1) = x % (2 ^ w - 1)
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  rcases m1_dvd_pow_mul_sub_one w k with ⟨c, hc⟩
  have hpow_pos : 1 ≤ 2 ^ (k * w) := Nat.one_le_two_pow
  have hpow_eq : 2 ^ (k * w) = (2 ^ w - 1) * c + 1 := by omega
  have hx_eq : x = (x % 2 ^ (k * w) + x / 2 ^ (k * w)) + (c * (x / 2 ^ (k * w))) * (2 ^ w - 1) := by
    calc x = 2 ^ (k * w) * (x / 2 ^ (k * w)) + x % 2 ^ (k * w) := (Nat.div_add_mod x (2 ^ (k * w))).symm
      _ = ((2 ^ w - 1) * c + 1) * (x / 2 ^ (k * w)) + x % 2 ^ (k * w) := by rw [hpow_eq]
      _ = (x % 2 ^ (k * w) + x / 2 ^ (k * w)) + (c * (x / 2 ^ (k * w))) * (2 ^ w - 1) := by ring
  conv_rhs => rw [hx_eq]
  rw [Nat.add_mul_mod_self_right]

private theorem foldMersenneStep_mod (w k x : ℕ) (hk : 0 < k) :
    (foldMersenneStep (Nat.mul k w) (Nat.sub (Nat.shiftLeft 1 (Nat.mul k w)) 1) x) % (2 ^ w - 1) =
      x % (2 ^ w - 1) := by
  unfold foldMersenneStep
  rw [strictB_eq]
  cases h : Nat.beq (Nat.shiftRight x (Nat.mul k w)) 0
  · change (Nat.land x _ + Nat.shiftRight x _) % (2 ^ w - 1) = _
    exact land_add_shr_mod_mersenne w k x hk
  · rfl

private theorem reduceModMersenne_eq (fuel w x : ℕ) (hw : 0 < w) :
    reduceModMersenne fuel w (Nat.sub (Nat.shiftLeft 1 w) 1) x = x % (2 ^ w - 1) := by
  have hm1_eq : Nat.sub (Nat.shiftLeft 1 w) 1 = 2 ^ w - 1 := by
    change (1 <<< w) - 1 = 2 ^ w - 1
    rw [Nat.shiftLeft_eq, one_mul]
  induction fuel generalizing x with
  | zero =>
    unfold reduceModMersenne
    rw [hm1_eq]
    rfl
  | succ fuel ih =>
    unfold reduceModMersenne
    cases hle : Nat.ble x (Nat.sub (Nat.shiftLeft 1 w) 1)
    · dsimp only
      simp only [strictB_eq]
      rw [ih]
      have h1 := land_add_shr_mod_mersenne w 1 x (by decide)
      rw [show Nat.mul 1 w = w by simp [Nat.mul_eq]] at h1
      exact h1
    · dsimp only
      have hle' : x ≤ 2 ^ w - 1 := by rw [← hm1_eq]; exact Nat.ble_eq.mp hle
      cases heq : Nat.beq x (Nat.sub (Nat.shiftLeft 1 w) 1)
      · dsimp only
        have hne : x ≠ 2 ^ w - 1 := by
          intro h; rw [h, ← hm1_eq] at heq; simp at heq
        exact (Nat.mod_eq_of_lt (by omega)).symm
      · dsimp only
        have hx : x = 2 ^ w - 1 := by rw [← hm1_eq]; exact Nat.beq_eq.mp heq
        rw [hx, Nat.mod_self]

private theorem rotMersenne_eq (w sh z : ℕ) (hw : 2 ≤ w) (hsh : sh < w) :
    let m1 := 2 ^ w - 1
    rotMersenne w (Nat.sub (Nat.shiftLeft 1 w) 1) sh (z % m1) = (z <<< sh) % m1 := by
  dsimp only
  set m1 := 2 ^ w - 1
  have hm1_raw : Nat.sub (Nat.shiftLeft 1 w) 1 = m1 := by
    change (1 <<< w) - 1 = 2 ^ w - 1
    rw [Nat.shiftLeft_eq, one_mul]
  have hm1_pos : 0 < m1 := by
    dsimp [m1]
    have : 4 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
    omega
  set r := z % m1
  have hr_lt : r < m1 := Nat.mod_lt z hm1_pos
  unfold rotMersenne
  rw [hm1_raw]
  cases hcond : (Nat.beq sh 0 || Nat.beq r 0)
  · dsimp only
    simp only [Bool.or_eq_false_iff] at hcond
    have hsh_ne : sh ≠ 0 := fun h => by subst h; simp at hcond
    simp only [strictB_eq]
    set d := w - sh
    have hd_add : d + sh = w := by omega
    have hpow_w : 2 ^ d * 2 ^ sh = 2 ^ w := by rw [← pow_add, hd_add]
    set a := r % 2 ^ d
    set b := r / 2 ^ d
    have ha_lt : a < 2 ^ d := Nat.mod_lt r (Nat.two_pow_pos d)
    have hr_decomp : r = 2 ^ d * b + a := (Nat.div_add_mod r (2 ^ d)).symm
    have hr_lt_w : r < 2 ^ w := by dsimp [m1] at hr_lt; omega
    have hb_lt : b < 2 ^ sh := by
      apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ d)
      rw [hpow_w]
      omega
    have hlo_eq : Nat.land (Nat.shiftLeft r sh) m1 = a * 2 ^ sh := by
      change (r <<< sh) &&& (2 ^ w - 1) = a * 2 ^ sh
      rw [Nat.shiftLeft_eq, Nat.and_two_pow_sub_one_eq_mod]
      have hr_mul : r * 2 ^ sh = a * 2 ^ sh + b * 2 ^ w := by
        calc r * 2 ^ sh = (2 ^ d * b + a) * 2 ^ sh := by rw [hr_decomp]
          _ = a * 2 ^ sh + b * (2 ^ d * 2 ^ sh) := by ring
          _ = a * 2 ^ sh + b * 2 ^ w := by rw [hpow_w]
      have ha_sh_lt : a * 2 ^ sh < 2 ^ w := by
        rw [← hpow_w]
        exact Nat.mul_lt_mul_of_pos_right ha_lt (Nat.two_pow_pos sh)
      rw [hr_mul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha_sh_lt]
    have hhi_eq : Nat.shiftRight r (Nat.sub w sh) = b := by
      change r >>> d = b
      exact Nat.shiftRight_eq_div_pow r d
    rw [hlo_eq, hhi_eq]
    change a * 2 ^ sh + b = (z <<< sh) % m1
    have hrot_lt : a * 2 ^ sh + b < m1 := by
      by_cases ha_max : a + 1 = 2 ^ d
      · have hmul_eq : a * 2 ^ sh + 2 ^ sh = 2 ^ w := by
          calc a * 2 ^ sh + 2 ^ sh = (a + 1) * 2 ^ sh := by ring
            _ = 2 ^ w := by rw [ha_max, hpow_w]
        have hb_ne : b + 1 ≠ 2 ^ sh := by
          intro hb_max
          have hr_max : r + 1 = 2 ^ w := by
            calc r + 1 = 2 ^ d * b + (a + 1) := by rw [hr_decomp]; ring
              _ = 2 ^ d * b + 2 ^ d := by rw [ha_max]
              _ = 2 ^ d * (b + 1) := by ring
              _ = 2 ^ w := by rw [hb_max, hpow_w]
          dsimp [m1] at hr_lt
          omega
        dsimp [m1]
        omega
      · have ha2 : a + 2 ≤ 2 ^ d := by omega
        have hmul2 : a * 2 ^ sh + 2 ^ sh + 2 ^ sh ≤ 2 ^ w := by
          calc a * 2 ^ sh + 2 ^ sh + 2 ^ sh = (a + 2) * 2 ^ sh := by ring
            _ ≤ 2 ^ d * 2 ^ sh := Nat.mul_le_mul_right _ ha2
            _ = 2 ^ w := hpow_w
        dsimp [m1]
        omega
    have h1w : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    have hr_sh_eq : r * 2 ^ sh = (a * 2 ^ sh + b) + b * m1 := by
      dsimp [m1]
      calc r * 2 ^ sh = (2 ^ d * b + a) * 2 ^ sh := by rw [hr_decomp]
        _ = a * 2 ^ sh + b * (2 ^ d * 2 ^ sh) := by ring
        _ = a * 2 ^ sh + b * 2 ^ w := by rw [hpow_w]
        _ = a * 2 ^ sh + b * ((2 ^ w - 1) + 1) := by rw [Nat.sub_add_cancel h1w]
        _ = (a * 2 ^ sh + b) + b * (2 ^ w - 1) := by ring
    have hmod_r : (z * 2 ^ sh) % m1 = (r * 2 ^ sh) % m1 :=
      (Nat.mod_mul_mod z (2 ^ sh) m1).symm
    rw [Nat.shiftLeft_eq, hmod_r, hr_sh_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrot_lt]
  · dsimp only
    simp only [Bool.or_eq_true] at hcond
    rcases hcond with hsh0 | hr0
    · rw [Nat.beq_eq.mp hsh0, Nat.shiftLeft_zero]
    · have hr_z : r = 0 := Nat.beq_eq.mp hr0
      rw [hr_z, Nat.shiftLeft_eq, Nat.mul_mod, show z % m1 = r from rfl, hr_z, zero_mul, Nat.zero_mod]

theorem foldCellMersenneFast_eq (q bg s z : ℕ) :
    foldCellMersenneFast (mkPsFastEntry q bg) s z =
      foldCellFast q (Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1) s z := by
  unfold foldCellMersenneFast mkPsFastEntry
  dsimp only
  cases hq0 : Nat.beq q 0
  · have hq_pos : 0 < q := by
      have hne : q ≠ 0 := fun h => by subst h; simp at hq0
      omega
    unfold foldCellFast
    cases hz0 : Nat.beq z 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hz1 : Nat.beq z 1
      · simp only [Bool.false_eq_true, ↓reduceIte, strictB_eq]
        set w := Nat.mul 8 q
        have hw_eq : w = 8 * q := rfl
        have hw2 : 2 ≤ w := by omega
        have hw_pos : 0 < w := by omega
        rw [reduceModMersenne_eq 4 w _ hw_pos]
        rw [foldMersenneStep_mod w 2 _ (by decide),
            foldMersenneStep_mod w 4 _ (by decide),
            foldMersenneStep_mod w 8 _ (by decide),
            foldMersenneStep_mod w 16 _ (by decide),
            foldMersenneStep_mod w 32 _ (by decide),
            foldMersenneStep_mod w 64 _ (by decide),
            foldMersenneStep_mod w 128 _ (by decide)]
        have hsh_lt : Nat.mul 8 (Nat.mod s q) < w := by
          change 8 * (s % q) < 8 * q
          exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt s hq_pos) (by decide)
        rw [rotMersenne_eq w (Nat.mul 8 (Nat.mod s q)) z hw2 hsh_lt]
        change (z <<< (8 * (s % q))) % (2 ^ (8 * q) - 1) =
          Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s q))) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1)
        have hm1 : Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1 = 2 ^ (8 * q) - 1 := by
          change (1 <<< (8 * q)) - 1 = 2 ^ (8 * q) - 1
          rw [Nat.shiftLeft_eq, one_mul]
        rw [hm1]; rfl
      · simp only [↓reduceIte]
    · simp only [↓reduceIte]
  · rfl

def foldCellGmpFast (e : PsFastEntry) (s z : ℕ) : ℕ :=
  Bool.rec
    (Bool.rec
      (Bool.rec
        (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s e.q))) e.m1)
        (Nat.shiftLeft 1 (Nat.mul 8 (Nat.mod s e.q)))
        (Nat.beq z 1))
      0
      (Nat.beq z 0))
    (foldCellFast e.q e.m1 s z)
    (Nat.beq e.q 0)

theorem foldCellGmpFast_eq (q bg s z : ℕ) :
    foldCellGmpFast (mkPsFastEntry q bg) s z =
      foldCellFast q (Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1) s z := by
  unfold foldCellGmpFast mkPsFastEntry
  dsimp only
  cases hq0 : Nat.beq q 0
  · unfold foldCellFast
    cases hz0 : Nat.beq z 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hz1 : Nat.beq z 1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]
  · rfl

def packBatchCellFastAux (s z : ℕ) : List PsFastEntry → ℕ → ℕ
  | [], acc => acc
  | e :: rest, acc =>
    strictB (Nat.shiftRight (foldCellGmpFast e s z) 8) fun v =>
    strictB (boolMergeAdd acc v e.off24) fun acc' =>
    packBatchCellFastAux s z rest acc'

def packBatchCellFast (psF : List PsFastEntry) (s z : ℕ) : ℕ :=
  packBatchCellFastAux s z psF 0

theorem packBatchCellFast_eq (specs : List (ℕ × ℕ × ℕ)) (s z : ℕ) :
    packBatchCellFast (mkPsFast specs) s z =
      packBatchCell (specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg)) s z := by
  unfold packBatchCellFast packBatchCell
  suffices ∀ acc, packBatchCellFastAux s z (mkPsFast specs) acc =
      (specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg)).foldl
        (fun a t => Nat.add a (cellSpecWord t.1 t.2.1 t.2.2 s z)) acc from this 0
  induction specs with
  | nil => intro acc; rfl
  | cons hd rest ih =>
    rcases hd with ⟨q, bg, gi⟩
    intro acc
    simp only [mkPsFast, List.map_cons, packBatchCellFastAux, strictB_eq, boolMergeAdd_eq, List.foldl_cons]
    rw [foldCellGmpFast_eq q bg s z]
    exact ih _

def evalSubTreeFast (psF : List PsFastEntry) (maxSpan wTot m48 : ℕ)
    (d pw eS eE z : ℕ) : Option ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ → ℕ → ℕ → Option ℕ)
    (fun _ eS eE z =>
      Bool.rec none
        (some (Bool.rec (packBatchCellFast psF (Nat.add eS 1) z) 0 (Nat.beq z 0)))
        (Nat.ble (Nat.sub eE eS) maxSpan))
    (fun d ih pw eS eE z =>
      Bool.rec
        (let half := Nat.shiftLeft 1 d
         strictB (Nat.shiftRight pw (Nat.mul 288 half)) fun pwHi =>
         strictB (clampEdge (Nat.land pwHi m48)) fun eMid =>
         let bits := Nat.mul 8 (Nat.sub eMid eS)
         strictB (Nat.land z (Nat.sub (Nat.shiftLeft 1 bits) 1)) fun zLo =>
         strictB (Nat.shiftRight z bits) fun zHi =>
         match ih pw eS eMid zLo, ih pwHi eMid eE zHi with
         | some lo, some hi =>
           strictB lo fun lo' => strictB hi fun hi' =>
           some (boolMergeAdd lo' hi' (Nat.mul wTot half))
         | _, _ => none)
        (Bool.rec
          (let half := Nat.shiftLeft 1 d
           strictB (Nat.shiftRight pw (Nat.mul 288 half)) fun pwHi =>
           strictB (clampEdge (Nat.land pwHi m48)) fun eMid =>
           match ih pw eS eMid 0, ih pwHi eMid eE 0 with
           | some _, some _ => some 0
           | _, _ => none)
          (some 0)
          (Nat.ble (Nat.sub eE eS) maxSpan))
        (Nat.beq z 0))
    d pw eS eE z

private theorem evalSubTreeFast_zero (psF : List PsFastEntry) (maxSpan wTot m48 pw eS eE z : ℕ) :
    evalSubTreeFast psF maxSpan wTot m48 0 pw eS eE z =
      Bool.rec none
        (some (Bool.rec (packBatchCellFast psF (Nat.add eS 1) z) 0 (Nat.beq z 0)))
        (Nat.ble (Nat.sub eE eS) maxSpan) := rfl

private theorem evalSubTreeFast_succ (psF : List PsFastEntry) (maxSpan wTot m48 d pw eS eE z : ℕ) :
    evalSubTreeFast psF maxSpan wTot m48 (d + 1) pw eS eE z =
      Bool.rec
        (let half := Nat.shiftLeft 1 d
         strictB (Nat.shiftRight pw (Nat.mul 288 half)) fun pwHi =>
         strictB (clampEdge (Nat.land pwHi m48)) fun eMid =>
         let bits := Nat.mul 8 (Nat.sub eMid eS)
         strictB (Nat.land z (Nat.sub (Nat.shiftLeft 1 bits) 1)) fun zLo =>
         strictB (Nat.shiftRight z bits) fun zHi =>
         match evalSubTreeFast psF maxSpan wTot m48 d pw eS eMid zLo,
               evalSubTreeFast psF maxSpan wTot m48 d pwHi eMid eE zHi with
         | some lo, some hi =>
           strictB lo fun lo' => strictB hi fun hi' =>
           some (boolMergeAdd lo' hi' (Nat.mul wTot half))
         | _, _ => none)
        (Bool.rec
          (let half := Nat.shiftLeft 1 d
           strictB (Nat.shiftRight pw (Nat.mul 288 half)) fun pwHi =>
           strictB (clampEdge (Nat.land pwHi m48)) fun eMid =>
           match evalSubTreeFast psF maxSpan wTot m48 d pw eS eMid 0,
                 evalSubTreeFast psF maxSpan wTot m48 d pwHi eMid eE 0 with
           | some _, some _ => some 0
           | _, _ => none)
          (some 0)
          (Nat.ble (Nat.sub eE eS) maxSpan))
        (Nat.beq z 0) := rfl

private theorem evalSubTree_zero_local (ps : List (ℕ × ℕ × ℕ)) (maxSpan wTot m48 pw eS eE z : ℕ) :
    evalSubTree ps maxSpan wTot m48 0 pw eS eE z =
      (if Nat.ble (Nat.sub eE eS) maxSpan then
        some (if Nat.beq z 0 then 0 else packBatchCell ps (Nat.add eS 1) z)
       else none) := rfl

private theorem evalSubTree_succ_local (ps : List (ℕ × ℕ × ℕ)) (maxSpan wTot m48 d pw eS eE z : ℕ) :
    evalSubTree ps maxSpan wTot m48 (d + 1) pw eS eE z =
      (if Nat.beq z 0 then
        if Nat.ble (Nat.sub eE eS) maxSpan then some 0 else
          let half := Nat.shiftLeft 1 d
          let pwHi := Nat.shiftRight pw (Nat.mul 288 half)
          fBeq pwHi fun pwHi' =>
          let eMid := clampEdge (Nat.land pwHi' m48)
          fBeq eMid fun eMid' =>
          match evalSubTree ps maxSpan wTot m48 d pw eS eMid' 0,
                evalSubTree ps maxSpan wTot m48 d pwHi' eMid' eE 0 with
          | some _, some _ => some 0
          | _, _ => none
      else
        let half := Nat.shiftLeft 1 d
        let pwHi := Nat.shiftRight pw (Nat.mul 288 half)
        fBeq pwHi fun pwHi' =>
        let eMid := clampEdge (Nat.land pwHi' m48)
        fBeq eMid fun eMid' =>
        let bits := Nat.mul 8 (Nat.sub eMid' eS)
        let zLo := Nat.land z (Nat.sub (Nat.shiftLeft 1 bits) 1)
        let zHi := Nat.shiftRight z bits
        fBeq zLo fun zLo' => fBeq zHi fun zHi' =>
        match evalSubTree ps maxSpan wTot m48 d pw eS eMid' zLo',
              evalSubTree ps maxSpan wTot m48 d pwHi' eMid' eE zHi' with
        | some lo, some hi =>
          fBeq lo fun lo' => fBeq hi fun hi' =>
          some (if Nat.beq hi' 0 then lo' else Nat.add lo' (Nat.shiftLeft hi' (Nat.mul wTot half)))
        | _, _ => none) := rfl

theorem evalSubTreeFast_eq (specs : List (ℕ × ℕ × ℕ)) (maxSpan wTot m48 : ℕ) :
    ∀ d pw eS eE z,
      evalSubTreeFast (mkPsFast specs) maxSpan wTot m48 d pw eS eE z =
        evalSubTree (specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
          maxSpan wTot m48 d pw eS eE z := by
  intro d
  induction d with
  | zero =>
    intro pw eS eE z
    rw [evalSubTreeFast_zero, evalSubTree_zero_local]
    cases Nat.ble (Nat.sub eE eS) maxSpan
    · rfl
    · dsimp only
      simp only [↓reduceIte]
      cases Nat.beq z 0
      · dsimp only; simp [packBatchCellFast_eq]
      · rfl
  | succ d ih =>
    intro pw eS eE z
    rw [evalSubTreeFast_succ, evalSubTree_succ_local]
    cases hz : Nat.beq z 0
    · dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte, strictB_eq, fBeq_eq]
      rw [ih, ih]
      cases evalSubTree (specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
        maxSpan wTot m48 d pw eS (clampEdge (Nat.land (Nat.shiftRight pw (Nat.mul 288 (Nat.shiftLeft 1 d))) m48))
        (Nat.land z (Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 (Nat.sub (clampEdge (Nat.land (Nat.shiftRight pw (Nat.mul 288 (Nat.shiftLeft 1 d))) m48)) eS))) 1))
      · rfl
      · cases evalSubTree (specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
          maxSpan wTot m48 d (Nat.shiftRight pw (Nat.mul 288 (Nat.shiftLeft 1 d)))
          (clampEdge (Nat.land (Nat.shiftRight pw (Nat.mul 288 (Nat.shiftLeft 1 d))) m48)) eE
          (Nat.shiftRight z (Nat.mul 8 (Nat.sub (clampEdge (Nat.land (Nat.shiftRight pw (Nat.mul 288 (Nat.shiftLeft 1 d))) m48)) eS)))
        · rfl
        · simp only [strictB_eq, fBeq_eq, boolMergeAdd_eq, beq_merge_add]
    · dsimp only
      simp only [↓reduceIte]
      cases hsp : Nat.ble (Nat.sub eE eS) maxSpan
      · dsimp only
        simp only [Bool.false_eq_true, ↓reduceIte, strictB_eq, fBeq_eq]
        rw [ih, ih]
      · rfl

def evalBlockAdaptiveFast (psF : List PsFastEntry) (maxSpan wTot a1v a2v a3v m48 : ℕ)
    (d pw eS eE : ℕ) : Option ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ → ℕ → Option ℕ)
    (fun pw eS eE =>
      Bool.rec
        (Bool.rec none
          (strictB (segFFast a1v a2v a3v (Nat.add eS 1) (Nat.sub eE eS)) fun z =>
           evalSubTreeFast psF maxSpan wTot m48 0 pw eS eE z)
          (Nat.ble (Nat.sub eE eS) cap))
        (some 0)
        (Nat.beq eS eE))
    (fun d' ih pw eS eE =>
      Bool.rec
        (Bool.rec
          (let half := Nat.shiftLeft 1 d'
           strictB (Nat.shiftRight pw (Nat.mul 288 half)) fun pwHi =>
           strictB (clampEdge (Nat.land pwHi m48)) fun eMid =>
           match ih pw eS eMid, ih pwHi eMid eE with
           | some lo, some hi =>
             strictB lo fun lo' => strictB hi fun hi' =>
             some (boolMergeAdd lo' hi' (Nat.mul wTot half))
           | _, _ => none)
          (strictB (segFFast a1v a2v a3v (Nat.add eS 1) (Nat.sub eE eS)) fun z =>
           evalSubTreeFast psF maxSpan wTot m48 (Nat.add d' 1) pw eS eE z)
          (Nat.ble (Nat.sub eE eS) cap))
        (some 0)
        (Nat.beq eS eE))
    d pw eS eE

private theorem evalBlockAdaptiveFast_zero (psF : List PsFastEntry) (maxSpan wTot a1v a2v a3v m48 pw eS eE : ℕ) :
    evalBlockAdaptiveFast psF maxSpan wTot a1v a2v a3v m48 0 pw eS eE =
      Bool.rec
        (Bool.rec none
          (strictB (segFFast a1v a2v a3v (Nat.add eS 1) (Nat.sub eE eS)) fun z =>
           evalSubTreeFast psF maxSpan wTot m48 0 pw eS eE z)
          (Nat.ble (Nat.sub eE eS) cap))
        (some 0)
        (Nat.beq eS eE) := rfl

private theorem evalBlockAdaptiveFast_succ (psF : List PsFastEntry) (maxSpan wTot a1v a2v a3v m48 d' pw eS eE : ℕ) :
    evalBlockAdaptiveFast psF maxSpan wTot a1v a2v a3v m48 (d' + 1) pw eS eE =
      Bool.rec
        (Bool.rec
          (let half := Nat.shiftLeft 1 d'
           strictB (Nat.shiftRight pw (Nat.mul 288 half)) fun pwHi =>
           strictB (clampEdge (Nat.land pwHi m48)) fun eMid =>
           match evalBlockAdaptiveFast psF maxSpan wTot a1v a2v a3v m48 d' pw eS eMid,
                 evalBlockAdaptiveFast psF maxSpan wTot a1v a2v a3v m48 d' pwHi eMid eE with
           | some lo, some hi =>
             strictB lo fun lo' => strictB hi fun hi' =>
             some (boolMergeAdd lo' hi' (Nat.mul wTot half))
           | _, _ => none)
          (strictB (segFFast a1v a2v a3v (Nat.add eS 1) (Nat.sub eE eS)) fun z =>
           evalSubTreeFast psF maxSpan wTot m48 (Nat.add d' 1) pw eS eE z)
          (Nat.ble (Nat.sub eE eS) cap))
        (some 0)
        (Nat.beq eS eE) := rfl

private theorem evalBlockAdaptive_zero_local (ps : List (ℕ × ℕ × ℕ)) (maxSpan wTot a1v a2v a3v m48 pw eS eE : ℕ) :
    evalBlockAdaptive ps maxSpan wTot a1v a2v a3v m48 0 pw eS eE =
      (if Nat.beq eS eE then some 0
       else if Nat.ble (Nat.sub eE eS) cap then
         fBeq (segF a1v a2v a3v (Nat.add eS 1) (Nat.sub eE eS)) fun z =>
         evalSubTree ps maxSpan wTot m48 0 pw eS eE z
       else none) := rfl

private theorem evalBlockAdaptive_succ_local (ps : List (ℕ × ℕ × ℕ)) (maxSpan wTot a1v a2v a3v m48 d' pw eS eE : ℕ) :
    evalBlockAdaptive ps maxSpan wTot a1v a2v a3v m48 (d' + 1) pw eS eE =
      (if Nat.beq eS eE then some 0
       else if Nat.ble (Nat.sub eE eS) cap then
         fBeq (segF a1v a2v a3v (Nat.add eS 1) (Nat.sub eE eS)) fun z =>
         evalSubTree ps maxSpan wTot m48 (Nat.add d' 1) pw eS eE z
       else
         let half := Nat.shiftLeft 1 d'
         let pwHi := Nat.shiftRight pw (Nat.mul 288 half)
         fBeq pwHi fun pwHi' =>
         let eMid := clampEdge (Nat.land pwHi' m48)
         fBeq eMid fun eMid' =>
         match evalBlockAdaptive ps maxSpan wTot a1v a2v a3v m48 d' pw eS eMid',
               evalBlockAdaptive ps maxSpan wTot a1v a2v a3v m48 d' pwHi' eMid' eE with
         | some lo, some hi =>
           fBeq lo fun lo' => fBeq hi fun hi' =>
           some (if Nat.beq hi' 0 then lo' else Nat.add lo' (Nat.shiftLeft hi' (Nat.mul wTot half)))
         | _, _ => none) := rfl

theorem evalBlockAdaptiveFast_eq (specs : List (ℕ × ℕ × ℕ)) (maxSpan wTot a1v a2v a3v m48 : ℕ) :
    ∀ d pw eS eE,
      evalBlockAdaptiveFast (mkPsFast specs) maxSpan wTot a1v a2v a3v m48 d pw eS eE =
        evalBlockAdaptive (specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
          maxSpan wTot a1v a2v a3v m48 d pw eS eE := by
  intro d
  induction d with
  | zero =>
    intro pw eS eE
    rw [evalBlockAdaptiveFast_zero, evalBlockAdaptive_zero_local]
    cases Nat.beq eS eE
    · dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases Nat.ble (Nat.sub eE eS) cap
      · rfl
      · dsimp only; simp only [↓reduceIte, strictB_eq, fBeq_eq, segFFast_eq, evalSubTreeFast_eq]
    · rfl
  | succ d ih =>
    intro pw eS eE
    rw [evalBlockAdaptiveFast_succ, evalBlockAdaptive_succ_local]
    cases Nat.beq eS eE
    · dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases Nat.ble (Nat.sub eE eS) cap
      · dsimp only
        simp only [Bool.false_eq_true, ↓reduceIte, strictB_eq, fBeq_eq]
        rw [ih, ih]
        cases evalBlockAdaptive (specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
          maxSpan wTot a1v a2v a3v m48 d pw eS
          (clampEdge (Nat.land (Nat.shiftRight pw (Nat.mul 288 (Nat.shiftLeft 1 d))) m48))
        · rfl
        · cases evalBlockAdaptive (specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
            maxSpan wTot a1v a2v a3v m48 d (Nat.shiftRight pw (Nat.mul 288 (Nat.shiftLeft 1 d)))
            (clampEdge (Nat.land (Nat.shiftRight pw (Nat.mul 288 (Nat.shiftLeft 1 d))) m48)) eE
          · rfl
          · simp only [strictB_eq, fBeq_eq, boolMergeAdd_eq, beq_merge_add]
      · dsimp only
        simp only [↓reduceIte, strictB_eq, fBeq_eq, segFFast_eq, evalSubTreeFast_eq]
    · rfl

def tileEdge0Fast (lo0 r224 s0 : ℕ) : ℕ :=
  Nat.shiftRight (Nat.add (Nat.mul s0 lo0) r224) 224

def evalPageTreeFastAux (psF : List PsFastEntry) (maxSpan wTot a1v a2v a3v loWord lo0 r224 m48 rIn oMask : ℕ)
    (tileUnit : ℕ × ℕ) (dT b scLo eLo eHi : ℕ) : Option ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ → ℕ → ℕ → Option ℕ)
    (fun _ scLo eLo eHi =>
      Bool.rec
        (strictB (packedTileFast rIn oMask loWord scLo) fun pw =>
         evalBlockAdaptiveFast psF maxSpan wTot a1v a2v a3v m48 8 pw eLo eHi)
        (some 0)
        (Nat.beq eLo B0))
    (fun dT' ih b scLo eLo eHi =>
      let half := Nat.shiftLeft 1 dT'
      let bMid := Nat.add b half
      strictB (seedPowS tileUnit bMid).1 fun scMid =>
      strictB (clampEdge (tileEdge0Fast lo0 r224 scMid)) fun eMid =>
      match ih b scLo eLo eMid, ih bMid scMid eMid eHi with
      | some lo, some hi =>
        strictB lo fun lo' => strictB hi fun hi' =>
        some (boolMergeAdd lo' hi' (Nat.mul wTot (Nat.mul 256 half)))
      | _, _ => none)
    dT b scLo eLo eHi

def evalPageTreeFast (psF : List PsFastEntry) (maxSpan wTot a1v a2v a3v loWord lo0 r224 m48 rIn oMask : ℕ)
    (tileUnit : ℕ × ℕ) (dT b : ℕ) : Option ℕ :=
  strictB (seedPowS tileUnit b).1 fun scLo =>
  strictB (clampEdge (tileEdge0Fast lo0 r224 scLo)) fun eLo =>
  strictB (seedPowS tileUnit (Nat.add b (Nat.shiftLeft 1 dT))).1 fun scHi =>
  strictB (clampEdge (tileEdge0Fast lo0 r224 scHi)) fun eHi =>
  evalPageTreeFastAux psF maxSpan wTot a1v a2v a3v loWord lo0 r224 m48 rIn oMask tileUnit dT b scLo eLo eHi

private theorem tileEdge0Fast_eq (loWord m288 s0 : ℕ) :
    tileEdge0Fast (Nat.land loWord m288) (Nat.sub (Nat.shiftLeft 1 224) 1) s0 = tileEdge0 loWord m288 s0 := rfl

private theorem evalPageTreeFastAux_zero (psF : List PsFastEntry) (maxSpan wTot a1v a2v a3v loWord lo0 r224 m48 rIn oMask : ℕ)
    (tileUnit : ℕ × ℕ) (b scLo eLo eHi : ℕ) :
    evalPageTreeFastAux psF maxSpan wTot a1v a2v a3v loWord lo0 r224 m48 rIn oMask tileUnit 0 b scLo eLo eHi =
      Bool.rec
        (strictB (packedTileFast rIn oMask loWord scLo) fun pw =>
         evalBlockAdaptiveFast psF maxSpan wTot a1v a2v a3v m48 8 pw eLo eHi)
        (some 0)
        (Nat.beq eLo B0) := rfl

private theorem evalPageTreeFastAux_succ (psF : List PsFastEntry) (maxSpan wTot a1v a2v a3v loWord lo0 r224 m48 rIn oMask : ℕ)
    (tileUnit : ℕ × ℕ) (dT' b scLo eLo eHi : ℕ) :
    evalPageTreeFastAux psF maxSpan wTot a1v a2v a3v loWord lo0 r224 m48 rIn oMask tileUnit (dT' + 1) b scLo eLo eHi =
      (let half := Nat.shiftLeft 1 dT'
       let bMid := Nat.add b half
       strictB (seedPowS tileUnit bMid).1 fun scMid =>
       strictB (clampEdge (tileEdge0Fast lo0 r224 scMid)) fun eMid =>
       match evalPageTreeFastAux psF maxSpan wTot a1v a2v a3v loWord lo0 r224 m48 rIn oMask tileUnit dT' b scLo eLo eMid,
             evalPageTreeFastAux psF maxSpan wTot a1v a2v a3v loWord lo0 r224 m48 rIn oMask tileUnit dT' bMid scMid eMid eHi with
       | some lo, some hi =>
         strictB lo fun lo' => strictB hi fun hi' =>
         some (boolMergeAdd lo' hi' (Nat.mul wTot (Nat.mul 256 half)))
       | _, _ => none) := rfl

theorem evalPageTreeFast_eq (specs : List (ℕ × ℕ × ℕ)) (maxSpan wTot loWord m288 m48 rIn oMask : ℕ)
    (tileUnit : ℕ × ℕ) (dT b : ℕ) :
    evalPageTreeFast (mkPsFast specs) maxSpan wTot a1.val a2.val a3.val loWord
      (Nat.land loWord m288) (Nat.sub (Nat.shiftLeft 1 224) 1) m48 rIn oMask tileUnit dT b =
    evalPageTree (specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
      maxSpan wTot loWord m288 m48 rIn oMask tileUnit dT b := by
  unfold evalPageTreeFast
  simp only [strictB_eq, tileEdge0Fast_eq]
  suffices ∀ d b scLo eLo eHi,
      scLo = (seedPowS tileUnit b).1 →
      eLo = clampEdge (tileEdge0 loWord m288 scLo) →
      eHi = clampEdge (tileEdge0 loWord m288 (seedPowS tileUnit (b + 2 ^ d)).1) →
      evalPageTreeFastAux (mkPsFast specs) maxSpan wTot a1.val a2.val a3.val loWord
        (Nat.land loWord m288) (Nat.sub (Nat.shiftLeft 1 224) 1) m48 rIn oMask tileUnit d b scLo eLo eHi =
      evalPageTree (specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
        maxSpan wTot loWord m288 m48 rIn oMask tileUnit d b by
    refine this dT b _ _ _ rfl rfl ?_
    have hsh : Nat.add b (Nat.shiftLeft 1 dT) = b + 2 ^ dT := by
      change b + (1 <<< dT) = b + 2 ^ dT
      rw [Nat.shiftLeft_eq, one_mul]
    rw [hsh]
  intro d
  induction d with
  | zero =>
    intro b scLo eLo eHi hsc heLo heHi
    rw [evalPageTreeFastAux_zero, evalPageTree_zero]
    unfold evalTileBlock
    dsimp only
    simp only [fBeq_eq, strictB_eq]
    subst hsc; subst heLo; subst heHi
    cases Nat.beq (clampEdge (tileEdge0 loWord m288 (seedPowS tileUnit b).1)) B0
    · dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte, evalBlockAdaptiveFast_eq]
      rfl
    · rfl
  | succ d ih =>
    intro b scLo eLo eHi hsc heLo heHi
    rw [evalPageTreeFastAux_succ, evalPageTree_succ]
    dsimp only
    simp only [strictB_eq, tileEdge0Fast_eq]
    have hhalf : Nat.shiftLeft 1 d = 2 ^ d := by change 1 <<< d = 2 ^ d; rw [Nat.shiftLeft_eq, one_mul]
    have hbMid : Nat.add b (Nat.shiftLeft 1 d) = b + 2 ^ d := by rw [hhalf]; rfl
    have hbHi : (Nat.add b (Nat.shiftLeft 1 d)) + 2 ^ d = b + 2 ^ (d + 1) := by
      rw [hbMid, Nat.pow_succ']; omega
    rw [ih b scLo eLo _ hsc heLo (by rw [hbMid]),
        ih (Nat.add b (Nat.shiftLeft 1 d)) _ _ eHi rfl rfl (by rw [hbHi]; exact heHi)]
    cases evalPageTree (specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
      maxSpan wTot loWord m288 m48 rIn oMask tileUnit d b
    · rfl
    · cases evalPageTree (specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
        maxSpan wTot loWord m288 m48 rIn oMask tileUnit d (Nat.add b (Nat.shiftLeft 1 d))
      · rfl
      · simp only [strictB_eq, fBeq_eq, boolMergeAdd_eq, beq_merge_add]

def applySwapFast (sh m x : ℕ) : ℕ :=
  strictB x fun x =>
  strictB (Nat.land (Nat.xor x (Nat.shiftRight x sh)) m) fun diff =>
  Nat.xor x (Nat.lor diff (Nat.shiftLeft diff sh))

def applySwapsFast : List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | (_, _, sh, m) :: rest, x => applySwapsFast rest (applySwapFast sh m x)

theorem applySwapsFast_eq (steps : List (ℕ × ℕ × ℕ × ℕ)) (x : ℕ) :
    applySwapsFast steps x = applySwaps steps x := by
  induction steps generalizing x with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, j, sh, m⟩
    unfold applySwapsFast applySwaps applySwapFast applySwap
    simp only [strictB_eq, fBeq_eq]
    exact ih _

def splitWordLevelsFastAux : List (ℕ × ℕ) → ℕ → List ℕ → List ℕ
  | [], x, acc => x :: acc
  | (sh, mask) :: rest, x, acc =>
    Bool.rec
      (strictB (Nat.land x mask) fun lo =>
       strictB (Nat.shiftRight x sh) fun hi =>
       splitWordLevelsFastAux rest lo (splitWordLevelsFastAux rest hi acc))
      (splitWordLevelsFastAux rest 0 (splitWordLevelsFastAux rest 0 acc))
      (Nat.beq x 0)

def splitWordLevelsFast (levels : List (ℕ × ℕ)) (x : ℕ) : List ℕ :=
  splitWordLevelsFastAux levels x []

theorem splitWordLevelsFast_eq (levels : List (ℕ × ℕ)) (x : ℕ) :
    splitWordLevelsFast levels x = splitWordLevels levels x := by
  unfold splitWordLevelsFast
  suffices ∀ y acc, splitWordLevelsFastAux levels y acc = splitWordLevels levels y ++ acc by
    simpa using this x []
  induction levels with
  | nil => intro y acc; rfl
  | cons hd tl ih =>
    rcases hd with ⟨sh, mask⟩
    intro y acc
    unfold splitWordLevelsFastAux splitWordLevels
    cases Nat.beq y 0
    · simp only [Bool.false_eq_true, ↓reduceIte, strictB_eq, fBeq_eq, ih, List.append_assoc]
    · simp only [↓reduceIte, ih, List.append_assoc]

def packOne72AuxFast (m6 m8 : ℕ) (chunks : List ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Option ℕ
  | [], _, acc => some acc
  | sl :: rest, sh, acc =>
    let w := chunks.getD sl.1 0
    strictB (Nat.land (Nat.shiftRight w sl.2) m8) fun r8 =>
    strictB (Nat.land r8 m6) fun r6 =>
    Bool.rec none
      (strictB (boolMergeAdd acc r6 sh) fun acc' =>
       packOne72AuxFast m6 m8 chunks rest (Nat.add sh 6) acc')
      (Nat.beq r8 r6)

def packAll72FastAux (m6 m8 : ℕ) (chunks : List ℕ) : List (List (ℕ × ℕ)) → Option (List ℕ)
  | [] => some []
  | g :: gs =>
    match packOne72AuxFast m6 m8 chunks g 0 0, packAll72FastAux m6 m8 chunks gs with
    | some w, some ws => some (w :: ws)
    | _, _ => none

private theorem packOne72Aux_cons_local (m6 m8 : ℕ) (chunks : List ℕ) (sl : ℕ × ℕ) (rest : List (ℕ × ℕ)) (sh acc : ℕ) :
    packOne72Aux m6 m8 chunks (sl :: rest) sh acc =
      (let w := chunks.getD sl.1 0
       let r8 := Nat.land (Nat.shiftRight w sl.2) m8
       let r6 := Nat.land r8 m6
       if Nat.beq r8 r6 then
         let acc' := if Nat.beq r6 0 then acc else Nat.add acc (Nat.shiftLeft r6 sh)
         fBeq acc' fun acc'' => packOne72Aux m6 m8 chunks rest (Nat.add sh 6) acc''
       else none) := rfl

theorem packAll72FastAux_eq (m6 m8 : ℕ) (chunks : List ℕ) (groups : List (List (ℕ × ℕ))) :
    packAll72FastAux m6 m8 chunks groups = packAll72 m6 m8 chunks groups := by
  have hone : ∀ slots sh acc, packOne72AuxFast m6 m8 chunks slots sh acc = packOne72Aux m6 m8 chunks slots sh acc := by
    intro slots
    induction slots with
    | nil => intro sh acc; rfl
    | cons sl rest ih =>
      intro sh acc
      unfold packOne72AuxFast
      rw [packOne72Aux_cons_local]
      dsimp only
      simp only [strictB_eq]
      cases Nat.beq (Nat.land (Nat.shiftRight (chunks.getD sl.1 0) sl.2) m8)
        (Nat.land (Nat.land (Nat.shiftRight (chunks.getD sl.1 0) sl.2) m8) m6)
      · rfl
      · dsimp only
        simp only [↓reduceIte, fBeq_eq, boolMergeAdd_eq, beq_merge_add, ih]
  induction groups with
  | nil => rfl
  | cons g gs ih =>
    unfold packAll72FastAux
    change _ = (match packOne72 m6 m8 chunks g, packAll72 m6 m8 chunks gs with
      | some w, some ws => some (w :: ws) | _, _ => none)
    unfold packOne72
    rw [hone, ih]

def trimFast : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | (w, h, m) :: t, x =>
    strictB x fun x =>
    strictB (Nat.shiftRight x h) fun hi =>
    Bool.rec
      (strictB (Nat.add (Nat.land x m) (Nat.shiftLeft (Nat.land hi m) w)) fun y => trimFast t y)
      (strictB (Nat.land x m) fun y => trimFast t y)
      (Nat.beq hi 0)

theorem trimFast_eq (t : List (ℕ × ℕ × ℕ)) : ∀ x, trimFast t x = trim t x := by
  induction t with
  | nil => intro x; rfl
  | cons hd tl ih =>
    rcases hd with ⟨w, h, m⟩
    intro x
    unfold trimFast trim
    simp only [strictB_eq, Bmor10797aConv.forceN_eq]
    cases h0 : Nat.beq (Nat.shiftRight x h) 0
    · exact ih _
    · rw [Nat.beq_eq.mp h0]
      have hz : Nat.shiftLeft (Nat.land 0 m) w = 0 := by
        change (0 &&& m) <<< w = 0
        simp
      rw [hz, show Nat.add (Nat.land x m) 0 = Nat.land x m from Nat.add_zero _, ih]

def trZFast (t : List (ℕ × ℕ × ℕ)) (x : ℕ) : ℕ :=
  Bool.rec (trimFast t x) 0 (Nat.beq x 0)

theorem trZFast_eq (t : List (ℕ × ℕ × ℕ)) (x : ℕ) : trZFast t x = trZBeq t x := by
  unfold trZFast
  rw [trZBeq_eq, trZ_eq]
  cases h : Nat.beq x 0
  · exact trimFast_eq t x
  · rw [Nat.beq_eq.mp h, ← trimFast_eq t 0]
    have h0 : ∀ tbl, trimFast tbl 0 = 0 := by
      intro tbl
      induction tbl with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨w, hh, m⟩
        unfold trimFast
        simp only [strictB_eq]
        have hs : Nat.beq (Nat.shiftRight 0 hh) 0 = true := by
          change Nat.beq (0 >>> hh) 0 = true; simp
        rw [hs]
        have hl : Nat.land 0 m = 0 := by change (0 &&& m) = 0; simp
        change trimFast tl (Nat.land 0 m) = 0
        rw [hl, ih]
    exact (h0 t).symm

def unpackGroupQuads21Fast (mask18 : ℕ) (tbl21 : List (ℕ × ℕ × ℕ)) (wG : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  Bool.rec
    (strictB (trZFast tbl21 (Nat.land wG mask18)) fun q0 =>
     strictB (trZFast tbl21 (Nat.land (Nat.shiftRight wG 18) mask18)) fun q1 =>
     strictB (trZFast tbl21 (Nat.land (Nat.shiftRight wG 36) mask18)) fun q2 =>
     strictB (trZFast tbl21 (Nat.land (Nat.shiftRight wG 54) mask18)) fun q3 =>
     (q0, q1, q2, q3))
    (0, 0, 0, 0)
    (Nat.beq wG 0)

theorem unpackGroupQuads21Fast_eq (mask18 : ℕ) (tbl21 : List (ℕ × ℕ × ℕ)) (wG : ℕ) :
    unpackGroupQuads21Fast mask18 tbl21 wG = unpackGroupQuads21 mask18 tbl21 wG := by
  unfold unpackGroupQuads21Fast unpackGroupQuads21
  cases h : Nat.beq wG 0
  · simp only [strictB_eq, trZFast_eq]
  · rw [Nat.beq_eq.mp h, ← trZFast_eq, ← trZFast_eq, ← trZFast_eq, ← trZFast_eq]
    have h0 : Nat.land 0 mask18 = 0 := by change 0 &&& mask18 = 0; simp
    have hs : ∀ k, Nat.land (Nat.shiftRight 0 k) mask18 = 0 := fun k => by
      change (0 >>> k) &&& mask18 = 0; simp
    rw [h0, hs 18, hs 36, hs 54]
    rfl

structure BktPreCtxV4 where
  psF : List PsFastEntry
  wTot : ℕ
  a1v : ℕ
  a2v : ℕ
  a3v : ℕ
  lo0 : ℕ
  r224 : ℕ
  m288 : ℕ
  m48 : ℕ
  rIn : ℕ
  oMask : ℕ
  m6 : ℕ
  m8 : ℕ
  mask18 : ℕ
  unrotSteps : List (ℕ × ℕ × ℕ × ℕ)
  splitLevels : List (ℕ × ℕ)
  tbl21 : List (ℕ × ℕ × ℕ)

def mkBktPreCtxV4 (specs : List (ℕ × ℕ × ℕ)) (n72 d72 dTile loWord : ℕ) : BktPreCtxV4 :=
  let p := Nat.add 8 dTile
  let wTot := Nat.mul 72 n72
  let wChunk := Nat.mul 72 (Nat.shiftLeft 1 p)
  let m288 := Nat.sub (Nat.shiftLeft 1 288) 1
  let r224 := Nat.sub (Nat.shiftLeft 1 224) 1
  let m48 := Nat.sub (Nat.shiftLeft 1 48) 1
  ⟨mkPsFast specs, wTot, a1.val, a2.val, a3.val,
   Nat.land loWord m288, r224, m288, m48,
   r224 * repFast, m48 * repFast,
   Bmor10797aCore.Stage1Bridge.blockMask p 72 6,
   Bmor10797aCore.Stage1Bridge.blockMask p 72 8,
   Bmor10797aCore.Stage1Bridge.blockMask p 72 18,
   mkUnrotSteps 72 p d72,
   mkSplitBitLevels wChunk d72,
   Bmor10797aCore.Stage1Bridge.tables p 21 72⟩

def forceBktPreCtxV4 {A : Type} (c : BktPreCtxV4) (f : BktPreCtxV4 → A) : A :=
  forcePsFast c.psF fun psF =>
  strictB c.wTot fun wTot =>
  strictB c.a1v fun a1v =>
  strictB c.a2v fun a2v =>
  strictB c.a3v fun a3v =>
  strictB c.lo0 fun lo0 =>
  strictB c.r224 fun r224 =>
  strictB c.m288 fun m288 =>
  strictB c.m48 fun m48 =>
  strictB c.rIn fun rIn =>
  strictB c.oMask fun oMask =>
  strictB c.m6 fun m6 =>
  strictB c.m8 fun m8 =>
  strictB c.mask18 fun mask18 =>
  forceSwaps c.unrotSteps fun unrotSteps =>
  forceSplitLevels c.splitLevels fun splitLevels =>
  forceTables c.tbl21 fun tbl21 =>
  f ⟨psF, wTot, a1v, a2v, a3v, lo0, r224, m288, m48, rIn, oMask, m6, m8, mask18, unrotSteps, splitLevels, tbl21⟩

theorem forceBktPreCtxV4_eq {A : Type} (c : BktPreCtxV4) (f : BktPreCtxV4 → A) :
    forceBktPreCtxV4 c f = f c := by
  rcases c with ⟨psF, wTot, a1v, a2v, a3v, lo0, r224, m288, m48, rIn, oMask, m6, m8, mask18, unrot, splitL, tbl⟩
  unfold forceBktPreCtxV4
  simp only [forcePsFast_eq, strictB_eq, forceSwaps_eq, forceSplitLevels_eq, forceTables_eq]

def evalChunk72OneV4 (c : BktPreCtxV4) (maxSpan loWord : ℕ) (tileUnit : ℕ × ℕ) (dTile : ℕ)
    (groups : List (List (ℕ × ℕ))) (bLo : ℕ) : Option (List ℕ) :=
  match evalPageTreeFast c.psF maxSpan c.wTot c.a1v c.a2v c.a3v loWord c.lo0 c.r224 c.m48 c.rIn c.oMask tileUnit dTile bLo with
  | none => none
  | some pgW =>
    strictB pgW fun pgW' =>
    Bool.rec
      (strictB (applySwapsFast c.unrotSteps pgW') fun rot =>
       let chunks := splitWordLevelsFast c.splitLevels rot
       packAll72FastAux c.m6 c.m8 chunks groups)
      (some (List.replicate groups.length 0))
      (Nat.beq pgW' 0)

private theorem evalChunkPack72Aux_one (ps : List (ℕ × ℕ × ℕ)) (maxSpan wTot loWord m288 m48 rIn oMask : ℕ)
    (tileUnit : ℕ × ℕ) (dTile m6 m8 : ℕ)
    (unrotSteps : List (ℕ × ℕ × ℕ × ℕ)) (splitLevels : List (ℕ × ℕ))
    (groups : List (List (ℕ × ℕ))) (bLo : ℕ) :
    evalChunkPack72Aux ps maxSpan wTot loWord m288 m48 rIn oMask tileUnit dTile m6 m8
      unrotSteps splitLevels groups 10 bLo 1 =
    (match evalPageTree ps maxSpan wTot loWord m288 m48 rIn oMask tileUnit dTile bLo with
     | none => none
     | some pgW =>
       fBeq pgW fun pgW' =>
       if Nat.beq pgW' 0 then some (List.replicate groups.length 0)
       else
         let rot := applySwaps unrotSteps pgW'
         fBeq rot fun rot' =>
         let chunks := splitWordLevels splitLevels rot'
         packAll72 m6 m8 chunks groups) := rfl

theorem evalChunk72OneV4_eq {c : BktPreCtxV4} {specs : List (ℕ × ℕ × ℕ)} {n72 d72 dTile loWord : ℕ}
    (hc : c = mkBktPreCtxV4 specs n72 d72 dTile loWord)
    (maxSpan : ℕ) (tileUnit : ℕ × ℕ) (groups : List (List (ℕ × ℕ))) (bLo : ℕ) :
    evalChunk72OneV4 c maxSpan loWord tileUnit dTile groups bLo =
      evalChunkPack72 (specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
        maxSpan n72 d72 loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1)
        ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
        tileUnit dTile bLo 1 groups := by
  subst hc
  unfold evalChunk72OneV4 evalChunkPack72 mkBktPreCtxV4
  dsimp only
  simp only [fBeq_eq, forceSwaps_eq, forceSplitLevels_eq]
  rw [evalPageTreeFast_eq, evalChunkPack72Aux_one]
  cases evalPageTree (specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
    maxSpan (Nat.mul 72 n72) loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1)
    ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) tileUnit dTile bLo
  · rfl
  · simp only [strictB_eq, fBeq_eq]
    cases Nat.beq _ 0
    · dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte, strictB_eq, fBeq_eq, applySwapsFast_eq, splitWordLevelsFast_eq, packAll72FastAux_eq]
    · rfl

def evalChunkOneV4 (c : BktPreCtxV4) (maxSpan loWord : ℕ) (tileUnit : ℕ × ℕ) (dTile : ℕ)
    (groups : List (List (ℕ × ℕ))) (bLo : ℕ) : Option (List (ℕ × ℕ × ℕ × ℕ)) :=
  match evalChunk72OneV4 c maxSpan loWord tileUnit dTile groups bLo with
  | none => none
  | some bk => some (bk.map fun wG => unpackGroupQuads21 c.mask18 c.tbl21 wG)

theorem evalChunkOneV4_eq {c : BktPreCtxV4} {specs : List (ℕ × ℕ × ℕ)} {n72 d72 dTile loWord : ℕ}
    (hc : c = mkBktPreCtxV4 specs n72 d72 dTile loWord)
    (maxSpan : ℕ) (tileUnit : ℕ × ℕ) (groups : List (List (ℕ × ℕ))) (bLo : ℕ) :
    evalChunkOneV4 c maxSpan loWord tileUnit dTile groups bLo =
      evalChunkPack21Q (specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
        maxSpan n72 d72 loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1)
        ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
        tileUnit dTile bLo 1 groups := by
  unfold evalChunkOneV4 evalChunkPack21Q
  rw [evalChunk72OneV4_eq hc]
  subst hc
  dsimp only [mkBktPreCtxV4]
  cases evalChunkPack72 (specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
    maxSpan n72 d72 loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1)
    ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) tileUnit dTile bLo 1 groups
  · rfl
  · simp only [fBeq_eq, forceTables_eq]

def natListEq : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && natListEq xs ys
  | _, _ => false

theorem natListEq_sound : ∀ {xs ys}, natListEq xs ys = true → xs = ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons _ _ => cases h
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => cases h
    | cons y ys =>
      unfold natListEq at h
      simp only [Bool.and_eq_true, Nat.beq_eq] at h
      rw [h.1, ih h.2]

def quadEq (a b : ℕ × ℕ × ℕ × ℕ) : Bool :=
  Nat.beq a.1 b.1 && Nat.beq a.2.1 b.2.1 && Nat.beq a.2.2.1 b.2.2.1 && Nat.beq a.2.2.2 b.2.2.2

def quadListEq : List (ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [], [] => true
  | x :: xs, y :: ys => quadEq x y && quadListEq xs ys
  | _, _ => false

theorem quadListEq_sound : ∀ {xs ys}, quadListEq xs ys = true → xs = ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons _ _ => cases h
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => cases h
    | cons y ys =>
      rcases x with ⟨x0, x1, x2, x3⟩
      rcases y with ⟨y0, y1, y2, y3⟩
      unfold quadListEq quadEq at h
      simp only [Bool.and_eq_true, Nat.beq_eq] at h
      rcases h with ⟨hxy, htl⟩
      rcases hxy with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
      rw [h0, h1, h2, h3, ih htl]

def checkChunk72OneV4 (c : BktPreCtxV4) (maxSpan loWord : ℕ) (tileUnit : ℕ × ℕ) (dTile : ℕ)
    (groups : List (List (ℕ × ℕ))) (bLo : ℕ) (bk : List ℕ) : Bool :=
  match evalChunk72OneV4 c maxSpan loWord tileUnit dTile groups bLo with
  | none => false
  | some xs => natListEq xs bk

def checkChunkBatch72V4 (specs : List (ℕ × ℕ × ℕ)) (maxSpan n72 d72 loWord : ℕ) (tileUnit : ℕ × ℕ)
    (dTile : ℕ) (groups : List (List (ℕ × ℕ))) (cm : List (ℕ × ℕ)) (cb : List (List ℕ)) : Bool :=
  forceBktPreCtxV4 (mkBktPreCtxV4 specs n72 d72 dTile loWord) fun c =>
  let rec loop : List (ℕ × ℕ) → List (List ℕ) → Bool
    | [], [] => true
    | (bC, nPC) :: restM, bk :: restB =>
      Nat.beq nPC 1 && checkChunk72OneV4 c maxSpan loWord tileUnit dTile groups bC bk && loop restM restB
    | _, _ => false
  loop cm cb

def checkChunkOneV4 (c : BktPreCtxV4) (maxSpan loWord : ℕ) (tileUnit : ℕ × ℕ) (dTile : ℕ)
    (groups : List (List (ℕ × ℕ))) (bLo : ℕ) (bkQ : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  match evalChunkOneV4 c maxSpan loWord tileUnit dTile groups bLo with
  | none => false
  | some xs => quadListEq xs bkQ

def checkChunkBatch21QV4 (specs : List (ℕ × ℕ × ℕ)) (maxSpan n72 d72 loWord : ℕ) (tileUnit : ℕ × ℕ)
    (dTile : ℕ) (groups : List (List (ℕ × ℕ))) (cm : List (ℕ × ℕ))
    (cb : List (List (ℕ × ℕ × ℕ × ℕ))) : Bool :=
  forceBktPreCtxV4 (mkBktPreCtxV4 specs n72 d72 dTile loWord) fun c =>
  let rec loop : List (ℕ × ℕ) → List (List (ℕ × ℕ × ℕ × ℕ)) → Bool
    | [], [] => true
    | (bC, nPC) :: restM, bkQ :: restB =>
      Nat.beq nPC 1 && checkChunkOneV4 c maxSpan loWord tileUnit dTile groups bC bkQ && loop restM restB
    | _, _ => false
  loop cm cb

theorem chunksEvalOk21Q_of_batchV4 {specs ps : List (ℕ × ℕ × ℕ)} {maxSpan n72 d72 loWord : ℕ}
    {tileUnit : ℕ × ℕ} {dTile : ℕ} {groups : List (List (ℕ × ℕ))}
    {cm : List (ℕ × ℕ)} {cb : List (List (ℕ × ℕ × ℕ × ℕ))}
    (hps : ps = specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
    (hok : checkChunkBatch21QV4 specs maxSpan n72 d72 loWord tileUnit dTile groups cm cb = true) :
    ChunksEvalOk21Q ps maxSpan n72 d72 loWord tileUnit dTile groups cm cb := by
  subst hps
  unfold checkChunkBatch21QV4 at hok
  rw [forceBktPreCtxV4_eq] at hok
  induction cm generalizing cb with
  | nil =>
    cases cb with
    | nil => exact ChunksEvalOk21Q.nil
    | cons _ _ => cases hok
  | cons p restM ih =>
    rcases p with ⟨bC, nPC⟩
    cases cb with
    | nil => cases hok
    | cons bkQ restB =>
      change (Nat.beq nPC 1 && checkChunkOneV4 (mkBktPreCtxV4 specs n72 d72 dTile loWord) maxSpan loWord tileUnit dTile groups bC bkQ && _) = true at hok
      simp only [Bool.and_eq_true, Nat.beq_eq] at hok
      rcases hok with ⟨⟨hn1, hch⟩, htl⟩
      unfold checkChunkOneV4 at hch
      rw [evalChunkOneV4_eq rfl] at hch
      cases hev : evalChunkPack21Q (specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
        maxSpan n72 d72 loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1)
        ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
        tileUnit dTile bC 1 groups with
      | none => rw [hev] at hch; cases hch
      | some xs =>
        rw [hev] at hch
        rw [← quadListEq_sound hch]
        subst hn1
        exact ChunksEvalOk21Q.cons rfl hev (ih htl)

theorem ChunksEvalOk21Q_append {ps : List (ℕ × ℕ × ℕ)} {maxSpan p72 d72 loWord : ℕ}
    {tileUnit : ℕ × ℕ} {dTile : ℕ} {groups : List (List (ℕ × ℕ))}
    {cm1 cm2 : List (ℕ × ℕ)} {cb1 cb2 : List (List (ℕ × ℕ × ℕ × ℕ))}
    (h1 : ChunksEvalOk21Q ps maxSpan p72 d72 loWord tileUnit dTile groups cm1 cb1)
    (h2 : ChunksEvalOk21Q ps maxSpan p72 d72 loWord tileUnit dTile groups cm2 cb2) :
    ChunksEvalOk21Q ps maxSpan p72 d72 loWord tileUnit dTile groups (cm1 ++ cm2) (cb1 ++ cb2) := by
  induction h1 with
  | nil => exact h2
  | cons hn1 hhd _ ih => exact ChunksEvalOk21Q.cons hn1 hhd ih

def unpackChunkBanks72To21Q (dTile : ℕ) (banks72 : List (List ℕ)) : List (List (ℕ × ℕ × ℕ × ℕ)) :=
  let p := Nat.add 8 dTile
  let mask18 := Bmor10797aCore.Stage1Bridge.blockMask p 72 18
  let tbl21 := Bmor10797aCore.Stage1Bridge.tables p 21 72
  banks72.map fun bk => bk.map fun wG => unpackGroupQuads21Fast mask18 tbl21 wG

theorem chunksEvalOk21Q_of_batch72V4 {specs ps : List (ℕ × ℕ × ℕ)} {maxSpan n72 d72 loWord : ℕ}
    {tileUnit : ℕ × ℕ} {dTile : ℕ} {groups : List (List (ℕ × ℕ))}
    {cm : List (ℕ × ℕ)} {cb72 : List (List ℕ)}
    (hps : ps = specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
    (hok : checkChunkBatch72V4 specs maxSpan n72 d72 loWord tileUnit dTile groups cm cb72 = true) :
    ChunksEvalOk21Q ps maxSpan n72 d72 loWord tileUnit dTile groups cm (unpackChunkBanks72To21Q dTile cb72) := by
  subst hps
  unfold checkChunkBatch72V4 at hok
  rw [forceBktPreCtxV4_eq] at hok
  unfold unpackChunkBanks72To21Q
  induction cm generalizing cb72 with
  | nil =>
    cases cb72 with
    | nil => exact ChunksEvalOk21Q.nil
    | cons _ _ => cases hok
  | cons pr restM ih =>
    rcases pr with ⟨bC, nPC⟩
    cases cb72 with
    | nil => cases hok
    | cons bk restB =>
      change (Nat.beq nPC 1 && checkChunk72OneV4 (mkBktPreCtxV4 specs n72 d72 dTile loWord) maxSpan loWord tileUnit dTile groups bC bk && _) = true at hok
      simp only [Bool.and_eq_true, Nat.beq_eq] at hok
      rcases hok with ⟨⟨hn1, hch⟩, htl⟩
      unfold checkChunk72OneV4 at hch
      rw [evalChunk72OneV4_eq rfl] at hch
      cases hev : evalChunkPack72 (specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
        maxSpan n72 d72 loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1)
        ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
        tileUnit dTile bC 1 groups with
      | none => rw [hev] at hch; cases hch
      | some xs =>
        rw [hev] at hch
        rw [← natListEq_sound hch]
        subst hn1
        simp only [List.map_cons]
        refine ChunksEvalOk21Q.cons rfl ?_ (ih htl)
        unfold evalChunkPack21Q
        rw [hev]
        simp only [fBeq_eq, forceTables_eq, unpackGroupQuads21Fast_eq]

def checkEwinV4 (loWord : ℕ) (tileUnit : ℕ × ℕ) (winTileLo nTilesWin : ℕ) (ewin : List ℕ) : Bool :=
  natListEq (buildTileWords loWord tileUnit winTileLo nTilesWin) ewin

theorem ewin_eq_of_checkV4 {loWord : ℕ} {tileUnit : ℕ × ℕ} {winTileLo nTilesWin : ℕ} {ewin : List ℕ}
    (h : checkEwinV4 loWord tileUnit winTileLo nTilesWin ewin = true) :
    ewin = buildTileWords loWord tileUnit winTileLo nTilesWin :=
  (natListEq_sound h).symm


def evalChunkBatch72V4 (c : BktPreCtxV4) (maxSpan loWord : ℕ) (tileUnit : ℕ × ℕ)
    (dTile : ℕ) (groups : List (List (ℕ × ℕ))) : List (ℕ × ℕ) → Option (List (List ℕ))
  | [] => some []
  | (bC, nPC) :: rest =>
    Bool.rec none
      (match evalChunk72OneV4 c maxSpan loWord tileUnit dTile groups bC,
            evalChunkBatch72V4 c maxSpan loWord tileUnit dTile groups rest with
       | some bk, some bks => some (bk :: bks)
       | _, _ => none)
      (Nat.beq nPC 1)

theorem chunksEvalOk21Q_of_evalBatch72V4 {c : BktPreCtxV4} {specs ps : List (ℕ × ℕ × ℕ)}
    {maxSpan n72 d72 loWord : ℕ} {tileUnit : ℕ × ℕ} {dTile : ℕ} {groups : List (List (ℕ × ℕ))}
    {cm : List (ℕ × ℕ)} {optCb : Option (List (List ℕ))}
    (hc : c = mkBktPreCtxV4 specs n72 d72 dTile loWord)
    (hps : ps = specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
    (hev : optCb = evalChunkBatch72V4 c maxSpan loWord tileUnit dTile groups cm)
    (hsome : optCb.isSome = true) :
    ChunksEvalOk21Q ps maxSpan n72 d72 loWord tileUnit dTile groups cm
      (unpackChunkBanks72To21Q dTile (optCb.getD [])) := by
  subst hc; subst hps
  cases optCb with
  | none => cases hsome
  | some cb72 =>
    dsimp only [Option.getD]
    have hsym : evalChunkBatch72V4 (mkBktPreCtxV4 specs n72 d72 dTile loWord)
        maxSpan loWord tileUnit dTile groups cm = some cb72 := hev.symm
    clear hev hsome
    unfold unpackChunkBanks72To21Q
    induction cm generalizing cb72 with
    | nil =>
      unfold evalChunkBatch72V4 at hsym
      injection hsym with hnil
      subst hnil
      exact ChunksEvalOk21Q.nil
    | cons pr restM ih =>
      rcases pr with ⟨bC, nPC⟩
      unfold evalChunkBatch72V4 at hsym
      cases hn1 : Nat.beq nPC 1
      · rw [hn1] at hsym; cases hsym
      · rw [hn1] at hsym
        dsimp only at hsym
        have hn_eq : nPC = 1 := Nat.beq_eq.mp hn1
        subst hn_eq
        rw [evalChunk72OneV4_eq rfl] at hsym
        cases h1 : evalChunkPack72 (specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
            maxSpan n72 d72 loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1)
            ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
            tileUnit dTile bC 1 groups with
        | none => rw [h1] at hsym; cases hsym
        | some bk =>
          rw [h1] at hsym
          cases h2 : evalChunkBatch72V4 (mkBktPreCtxV4 specs n72 d72 dTile loWord)
              maxSpan loWord tileUnit dTile groups restM with
          | none => rw [h2] at hsym; cases hsym
          | some bks =>
            rw [h2] at hsym
            injection hsym with hcons
            subst hcons
            simp only [List.map_cons]
            refine ChunksEvalOk21Q.cons rfl ?_ (ih bks h2)
            unfold evalChunkPack21Q
            rw [h1]
            simp only [fBeq_eq, forceTables_eq, unpackGroupQuads21Fast_eq]

theorem unpackGroupQuads21Fast_zero (mask18 : ℕ) (tbl21 : List (ℕ × ℕ × ℕ)) :
    unpackGroupQuads21Fast mask18 tbl21 0 = (0, 0, 0, 0) := rfl

theorem unpackChunkBanks72To21Q_append (dTile : ℕ) (a b : List (List ℕ)) :
    unpackChunkBanks72To21Q dTile (a ++ b) =
      unpackChunkBanks72To21Q dTile a ++ unpackChunkBanks72To21Q dTile b :=
  List.map_append

theorem ChunksEvalOk21Q_append72 {ps : List (ℕ × ℕ × ℕ)} {maxSpan p72 d72 loWord : ℕ}
    {tileUnit : ℕ × ℕ} {dTile : ℕ} {groups : List (List (ℕ × ℕ))}
    {cm1 cm2 : List (ℕ × ℕ)} {b1 b2 : List (List ℕ)}
    (h1 : ChunksEvalOk21Q ps maxSpan p72 d72 loWord tileUnit dTile groups cm1 (unpackChunkBanks72To21Q dTile b1))
    (h2 : ChunksEvalOk21Q ps maxSpan p72 d72 loWord tileUnit dTile groups cm2 (unpackChunkBanks72To21Q dTile b2)) :
    ChunksEvalOk21Q ps maxSpan p72 d72 loWord tileUnit dTile groups (cm1 ++ cm2)
      (unpackChunkBanks72To21Q dTile (b1 ++ b2)) := by
  rw [unpackChunkBanks72To21Q_append]
  exact ChunksEvalOk21Q_append h1 h2

def evalChunkBatch21QV4 (c : BktPreCtxV4) (maxSpan loWord : ℕ) (tileUnit : ℕ × ℕ)
    (dTile : ℕ) (groups : List (List (ℕ × ℕ))) : List (ℕ × ℕ) → Option (List (List (ℕ × ℕ × ℕ × ℕ)))
  | [] => some []
  | (bC, nPC) :: rest =>
    Bool.rec none
      (match evalChunkOneV4 c maxSpan loWord tileUnit dTile groups bC,
            evalChunkBatch21QV4 c maxSpan loWord tileUnit dTile groups rest with
       | some bk, some bks => some (bk :: bks)
       | _, _ => none)
      (Nat.beq nPC 1)

theorem chunksEvalOk21Q_of_evalBatch21QV4 {c : BktPreCtxV4} {specs ps : List (ℕ × ℕ × ℕ)}
    {maxSpan n72 d72 loWord : ℕ} {tileUnit : ℕ × ℕ} {dTile : ℕ} {groups : List (List (ℕ × ℕ))}
    {cm : List (ℕ × ℕ)} {optCb : Option (List (List (ℕ × ℕ × ℕ × ℕ)))}
    (hc : c = mkBktPreCtxV4 specs n72 d72 dTile loWord)
    (hps : ps = specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
    (hev : optCb = evalChunkBatch21QV4 c maxSpan loWord tileUnit dTile groups cm)
    (hsome : optCb.isSome = true) :
    ChunksEvalOk21Q ps maxSpan n72 d72 loWord tileUnit dTile groups cm (optCb.getD []) := by
  subst hc; subst hps
  cases optCb with
  | none => cases hsome
  | some cb21 =>
    dsimp only [Option.getD]
    have hsym : evalChunkBatch21QV4 (mkBktPreCtxV4 specs n72 d72 dTile loWord)
        maxSpan loWord tileUnit dTile groups cm = some cb21 := hev.symm
    clear hev hsome
    induction cm generalizing cb21 with
    | nil =>
      unfold evalChunkBatch21QV4 at hsym
      injection hsym with hnil
      subst hnil
      exact ChunksEvalOk21Q.nil
    | cons pr restM ih =>
      rcases pr with ⟨bC, nPC⟩
      unfold evalChunkBatch21QV4 at hsym
      cases hn1 : Nat.beq nPC 1
      · rw [hn1] at hsym; cases hsym
      · rw [hn1] at hsym
        dsimp only at hsym
        have hn_eq : nPC = 1 := Nat.beq_eq.mp hn1
        subst hn_eq
        rw [evalChunkOneV4_eq rfl] at hsym
        cases h1 : evalChunkPack21Q (specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
            maxSpan n72 d72 loWord (Nat.sub (Nat.shiftLeft 1 288) 1) (Nat.sub (Nat.shiftLeft 1 48) 1)
            ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
            tileUnit dTile bC 1 groups with
        | none => rw [h1] at hsym; cases hsym
        | some bk =>
          rw [h1] at hsym
          cases h2 : evalChunkBatch21QV4 (mkBktPreCtxV4 specs n72 d72 dTile loWord)
              maxSpan loWord tileUnit dTile groups restM with
          | none => rw [h2] at hsym; cases hsym
          | some bks =>
            rw [h2] at hsym
            injection hsym with hcons
            subst hcons
            exact ChunksEvalOk21Q.cons rfl h1 (ih bks h2)

end Conjectures.Goldbach.BmorPsiPerQSmall
end
