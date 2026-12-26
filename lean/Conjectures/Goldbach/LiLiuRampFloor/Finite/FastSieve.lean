import Conjectures.Goldbach.LiLiuRampFloor.Finite.Tables

/-! Each root prime contributes a periodic word shared by all pages.
A right shift sets the phase at the beginning of a page. The kernel
computes the union of these words and complements the result once. -/

namespace CentralRamp.Tile.FastSieve
open CentralRamp.Kernel2.Calc
noncomputable section

def repeatWord (p k : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 1
    (fun i z => Nat.lor z (Nat.shiftLeft z (Nat.shiftLeft p i))) k

def pattern (p n : Nat) : Nat :=
  let k := Nat.log2 n
  let z := repeatWord p k
  Nat.lor z (Nat.shiftLeft z (Nat.mul p (Nat.sub n (Nat.shiftLeft 1 k))))

private theorem positive {d : Nat} (hd : d ≠ 0) : 0 < lowBits d := by
  have := Nat.one_lt_two_pow hd
  have := mask_succ d
  omega

private theorem product {d : Nat} (hd : d ≠ 0) (n : Nat) :
    marks d n * lowBits d + 1 = 2^(d*n) := by
  rw [← shiftMarks_eq, shiftMarks, ite_eq_right hd]
  apply geometric_spec
  by_cases h : n = 0
  · subst n
    exact Nat.two_pow_pos _
  exact (Nat.log2_lt h).mp (Nat.lt_succ_self _)

private theorem append {d : Nat} (hd : d ≠ 0) (a b : Nat) :
    marks d a ||| (marks d b <<< (d*a)) = marks d (a+b) := by
  have hlt : marks d a < 2^(d*a) := by
    rw [marks, ← mask_succ]
    exact Nat.lt_succ_of_le (Nat.div_le_self _ _)
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hlt, Nat.shiftLeft_eq]
  apply Nat.eq_of_mul_eq_mul_right (positive hd)
  apply Nat.add_right_cancel (m := 1)
  rw [product hd, Nat.add_mul, Nat.mul_right_comm (marks d b) (2^(d*a)) (lowBits d),
    Nat.add_assoc, product hd, ← Nat.succ_mul, Nat.succ_eq_add_one, product hd,
    Nat.mul_add, Nat.pow_add, Nat.mul_comm (2^(d*b))]

private theorem repeat_eq {p : Nat} (hp : p ≠ 0) (k : Nat) :
    repeatWord p k = marks p (2^k) := by
  induction k with
  | zero =>
    change 1 = marks p (2^0)
    simp [marks, Nat.div_self (positive hp)]
  | succ k ih =>
    change repeatWord p k ||| (repeatWord p k <<< (p <<< k)) = _
    rw [ih, Nat.shiftLeft_eq p k, append hp, Nat.pow_add_one, Nat.mul_two]

private theorem overlap {p m a : Nat} (hp : p ≠ 0) (ha : a ≤ m) :
    marks p m ||| (marks p m <<< (p*a)) = marks p (a+m) := by
  have h1 := append hp a (m-a)
  have h2 := append hp (m-a) a
  rw [Nat.add_sub_of_le ha] at h1
  rw [Nat.sub_add_cancel ha] at h2
  have h3 : marks p (m-a) ||| marks p m = marks p m := by
    rw [← h2, ← Nat.or_assoc, Nat.or_self]
  calc
    _ = (marks p a ||| (marks p (m-a) <<< (p*a))) ||| (marks p m <<< (p*a)) := by
      rw [h1]
    _ = _ := by rw [Nat.or_assoc, ← Nat.shiftLeft_or_distrib, h3, append hp]

theorem pattern_eq {p n : Nat} (hp : p ≠ 0) (hn : n ≠ 0) :
    pattern p n = marks p n := by
  have hl := Nat.log2_self_le hn
  have hu : n < 2^(n.log2+1) := (Nat.log2_lt hn).mp (Nat.lt_succ_self _)
  rw [Nat.pow_add_one] at hu
  change repeatWord p n.log2 ||| (repeatWord p n.log2 <<< (p*(n-(1 <<< n.log2)))) = _
  rw [Nat.shiftLeft_eq 1, Nat.one_mul, repeat_eq hp,
    overlap hp (by omega : n-2^n.log2 ≤ 2^n.log2), Nat.sub_add_cancel hl]

def phase (u t p : Nat) := Nat.mod (Nat.add u (Nat.succ t)) p

def strikes (u w : Nat) : List Nat → Nat
  | [] => 0
  | t :: ts => strikes u w ts ||| stripe w (2*t+1) (u+t+1)

def finish (w z : Nat) : Nat := Nat.xor (lowBits w) (Nat.land (lowBits w) z)

private theorem finish_or (w a b : Nat) :
    finish w (a ||| b) = finish w a &&& (lowBits w ^^^ b) := by
  have rule : ∀ x y z : Bool, (x ^^ (x && (y || z))) = ((x ^^ (x && y)) && (x ^^ z)) := by
    decide
  change lowBits w ^^^ (lowBits w &&& (a ||| b)) =
    (lowBits w ^^^ (lowBits w &&& a)) &&& (lowBits w ^^^ b)
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or]
  exact rule _ _ _

theorem strikes_eq (u w : Nat) (ts : List Nat) :
    finish w (strikes u w ts) = removeMultiples u w ts := by
  induction ts with
  | nil =>
    change lowBits w ^^^ (lowBits w &&& 0) = lowBits w
    rw [Nat.and_zero,Nat.xor_zero]
  | cons t ts ih => rw [strikes,finish_or,ih,removeMultiples]

def shape (w t : Nat) := pattern (2*t+1) (w/(2*t+1)+2)

structure Template (w : Nat) where
  index : Nat
  bits : Nat
  stored : shape w index = bits

def cacheShape {w t v : Nat} (h : shape w t = v) : Template w := ⟨t,v,h⟩

def scanTemplates {w : Nat} (u : Nat) : List (Template w) → Nat :=
  List.rec (motive := fun _ => Nat) 0 fun x _ z =>
    let t := x.index
    let p := Nat.add (Nat.add t t) 1
    Nat.lor z (Nat.shiftRight x.bits (phase u t p))

theorem scanTemplates_eq {w : Nat} (u : Nat) (ts : List (Template w)) :
    scanTemplates u ts = strikes u w (ts.map Template.index) := by
  induction ts with
  | nil => rfl
  | cons x xs ih =>
    change scanTemplates u xs ||| (x.bits >>> ((u+(x.index+1)) % (x.index+x.index+1))) = _
    rw [ih, ← x.stored, shape,
      pattern_eq (p := 2*x.index+1) (n := w/(2*x.index+1)+2)
        (Nat.succ_ne_zero _) (Nat.succ_ne_zero _), List.map_cons, strikes,
      ← Nat.two_mul, ← Nat.add_assoc u x.index 1]
    rfl


open CentralRamp.Tile.Calc

structure Plan {r : Nat} (w : Nat) (s : Roots r) where
  entries : List (Template w)
  indices : entries.map Template.index = s.values

namespace Plan

variable {r w : Nat} {s : Roots r}

def screen (plan : Plan w s) (u : Nat) :=
  finish w (scanTemplates u plan.entries)

theorem agrees (plan : Plan w s) (u : Nat) :
    plan.screen u = removeMultiples u w s.values := by
  rw [screen, scanTemplates_eq, plan.indices, strikes_eq]

def save {u v : Nat} (plan : Plan w s) (ha : Cache.fits r u w)
    (he : plan.screen u = v) : Cache u w :=
  Cache.save s ha ((plan.agrees u).symm.trans he)

end Plan
end
end CentralRamp.Tile.FastSieve
