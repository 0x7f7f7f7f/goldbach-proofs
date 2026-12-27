import Conjectures.GaussianBeal.FourthDifference.TwinTransfer

namespace Twin
open GaussianBealOdd

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def spanB (f : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => f (start+n) && spanB f start n

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem readSpan {f : Nat → Bool} {l n i : Nat}
    (h : spanB f l n = true) (hl : l ≤ i) (hu : i < l+n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [spanB,Bool.and_eq_true] at h
    by_cases he : i = l+n
    · exact he.symm ▸ h.1
    · exact ih h.2 (by omega)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def val (p e : ℕ) (z : GaussianInt) : ℕ :=
  ((z.re + (e : ℤ) * z.im) % (p : ℤ)).toNat

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem val_eq {p : ℕ} (hp : 0 < p) (e : ℕ) (z : GaussianInt) :
    val p e z = ((z.re : ZMod p) + (e : ZMod p) * (z.im : ZMod p)).val := by
  let : NeZero p := ⟨Nat.ne_of_gt hp⟩
  unfold val
  rw [← ZMod.val_intCast (n := p)]
  simp only [Int.toNat_natCast, Int.cast_add, Int.cast_mul, Int.cast_natCast]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem val_lt {p : ℕ} (hp : 0 < p) (e : ℕ) (z : GaussianInt) :
    val p e z < p := by
  let : NeZero p := ⟨Nat.ne_of_gt hp⟩
  rw [val_eq hp]
  exact ZMod.val_lt _

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def evalHom {p e : ℕ} (he : (e * e + 1) % p = 0) : GaussianInt →+* ZMod p :=
  Zsqrtd.lift ⟨(e : ZMod p), by
    rw [Int.cast_neg, Int.cast_one, eq_neg_iff_add_eq_zero]
    have hz := (ZMod.natCast_eq_zero_iff (e * e + 1) p).mpr (Nat.dvd_of_mod_eq_zero he)
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hz⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem cast_val {p e : ℕ} (hp : 0 < p) (he : (e * e + 1) % p = 0)
    (z : GaussianInt) : (val p e z : ZMod p) = evalHom he z := by
  let : NeZero p := ⟨Nat.ne_of_gt hp⟩
  rw [val_eq hp, ZMod.natCast_zmod_val, mul_comm (e : ZMod p)]; rfl

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem val_shift_by {p e k : ℕ} (hp : 0 < p) {b : GaussianInt}
    (hr : -(k : ℤ) ≤ b.re) (hi : -(k : ℤ) ≤ b.im) :
    val p e b = ((b.re + (k : ℤ)).toNat + e * (b.im + (k : ℤ)).toNat +
      (p - ((1 + e) * k) % p)) % p := by
  have shift (x : ℤ) (hx : -(k : ℤ) ≤ x) :
      ((x + (k : ℤ)).toNat : ZMod p) = (x : ZMod p) + (k : ZMod p) := by
    have hn : 0 ≤ x + (k : ℤ) := by omega
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn, Int.cast_add, Int.cast_natCast]
  rw [val_eq hp, ← ZMod.val_natCast p]
  apply congrArg ZMod.val
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, shift b.re hr, shift b.im hi,
    Nat.cast_sub (Nat.mod_lt ((1 + e) * k) hp).le, ZMod.natCast_self, ZMod.natCast_mod]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  ring

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def div5 (j : ℕ) : G :=
  if j = 0 then 1 else if j = 1 then ⟨2,1⟩ else if j = 2 then ⟨2,-1⟩ else 5

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
structure Row where
  r : ℕ
  j : ℕ
  u : ℕ
  v : ℕ
  k : ℕ

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def base (t : Row) : G :=
  div5 t.j ^ (t.r-1) * (⟨t.u,t.v⟩ : G)^t.r

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def width (t : Row) : ℕ := 2*t.k+1

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
structure Gate where
  p : ℕ
  e : ℕ
  source : ℕ
  bits : ℕ

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def image (p s u : ℕ) : ℕ :=
  let w := u * (s + (p-u))
  (s^4 + 5*w^2 + (p - (5*w*s^2) % p)) % p

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def target (t : Row) (g : Gate) (z : ℕ) : ℕ :=
  (val g.p g.e (div5 t.j) * z^t.r) % g.p

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def valid (t : Row) (g : Gate) : Bool :=
  decide (0 < g.p) && ((g.e*g.e+1) % g.p == 0) &&
  spanB (fun u => g.source.testBit (image g.p (val g.p g.e (base t)) u)) 0 g.p &&
  spanB (fun z => !(g.source.testBit (target t g z)) || g.bits.testBit z) 0 g.p &&
  ((g.bits >>> g.p) % 2^(width t) == g.bits % 2^(width t))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def shift (t : Row) (g : Gate) (y : ℕ) :=
  (g.e*y+(g.p - ((1+g.e)*t.k) % g.p)) % g.p

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def point (t : Row) (x y : ℕ) : G := ⟨(x:ℤ)-t.k,(y:ℤ)-t.k⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def scan (t : Row) (y acc : ℕ) : List Gate → Bool
  | [] => spanB (fun x => !(acc.testBit x) ||
      decide (div5 t.j * (point t x y)^t.r = (base t)^4)) 0 (width t)
  | g::gs =>
    let z := acc &&& (g.bits >>> shift t g y)
    z == 0 || scan t y z gs

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def testRow (t : Row) (gs : List Gate) : Bool :=
  gs.all (valid t) && spanB (fun y => scan t y (2^(width t)-1) gs) 0 (width t)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def Complete (t : Row) : Prop :=
  ∀ a b z : G, a+b = base t → fifthFactor a b = div5 t.j * z^t.r →
    N z ≤ t.k ^ 2 → div5 t.j * z^t.r = (base t)^4

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem periodic {q m p i : ℕ} (hp : 0 < p) (eq : (q >>> p) % 2^m = q % 2^m)
    (hi : i < m+p) : q.testBit i = q.testBit (i % p) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hl : i < p
    · rw [Nat.mod_eq_of_lt hl]
    have h := congrArg (fun n : ℕ => n.testBit (i-p)) eq
    simp only [Nat.testBit_mod_two_pow,decide_eq_true (by omega : i-p < m),Bool.true_and,
      Nat.testBit_shiftRight,Nat.add_sub_of_le (by omega : p ≤ i)] at h
    rw [h,ih (i-p) (by omega) (by omega)]
    exact congrArg _ (Nat.mod_eq_sub_mod (by omega : p ≤ i)).symm

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem image_eq {p e : ℕ} (hp : 0 < p) (he : (e*e+1) % p=0)
    (a b : G) : image p (val p e (a+b)) (val p e a) = val p e (fifthFactor a b) := by
  let : NeZero p := ⟨by omega⟩
  have ha : val p e a ≤ p := (val_lt hp e a).le
  unfold image
  apply Eq.trans _ (Nat.mod_eq_of_lt (val_lt hp e (fifthFactor a b)))
  apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
  rw [Nat.cast_add,Nat.cast_sub (Nat.mod_lt _ hp).le,ZMod.natCast_self,ZMod.natCast_mod]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sub ha,
    ZMod.natCast_self,cast_val hp he,fifthFactor,map_add,map_mul,map_sub,map_ofNat,map_pow]
  ring

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem readGate {t : Row} {g : Gate} {a b z : G} {x y : ℕ}
    (h : a+b=base t) (hf : fifthFactor a b=div5 t.j*z^t.r)
    (hx : x < width t) (hz : z=point t x y) (ok : valid t g = true) :
    (g.bits >>> shift t g y).testBit x = true := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hp,he⟩,hu⟩,hv⟩,hm⟩ := ok
  have img := readSpan hu (Nat.zero_le (val g.p g.e a)) (by simpa using val_lt hp g.e a)
  have val_t : val g.p g.e (div5 t.j*z^t.r) = target t g (val g.p g.e z) := by
    unfold target
    refine (Nat.mod_eq_of_lt (val_lt hp g.e _)).symm.trans ?_
    apply (ZMod.natCast_eq_natCast_iff' _ _ g.p).mp
    rw [Nat.cast_mul,Nat.cast_pow,cast_val hp he,cast_val hp he,cast_val hp he,map_mul,map_pow]
  rw [← h,image_eq hp he,hf,val_t] at img
  have bit := readSpan hv (Nat.zero_le (val g.p g.e z)) (by simpa using val_lt hp g.e z)
  simp only [img,Bool.not_true,Bool.false_or] at bit
  have sh : shift t g y < g.p := Nat.mod_lt _ hp
  have eq : (shift t g y+x) % g.p = val g.p g.e z := by
    rw [hz,val_shift_by (k:=t.k) hp (by simp [point]) (by simp [point])]
    simp only [point,sub_add_cancel,Int.toNat_natCast,shift,Nat.mod_add_mod]
    rw [Nat.add_comm _ x,Nat.add_assoc]
  rwa [Nat.testBit_shiftRight,periodic hp hm (by omega : shift t g y+x<width t+g.p),eq]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem readScan {t : Row} {gs : List Gate} {a b z : G} {x y acc : ℕ}
    (h : a+b=base t) (hf : fifthFactor a b=div5 t.j*z^t.r)
    (hx : x < width t) (hz : z=point t x y) (hit : acc.testBit x = true)
    (ok : gs.all (valid t) = true) (s : scan t y acc gs = true) :
    div5 t.j * z^t.r = (base t)^4 := by
  induction gs generalizing acc with
  | nil =>
    rw [scan] at s
    have h0 := readSpan s (Nat.zero_le x) (by simpa)
    simpa only [hit,Bool.not_true,Bool.false_or,decide_eq_true_eq,←hz] using h0
  | cons g gs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have nextBit : (acc &&& (g.bits >>> shift t g y)).testBit x = true := by
      rw [Nat.testBit_and,hit,readGate h hf hx hz ok.1];rfl
    rw [scan,Bool.or_eq_true] at s
    rcases s with h0|s
    · rw [beq_iff_eq.mp h0] at nextBit
      simp at nextBit
    · exact ih nextBit ok.2 s

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem complete {t : Row} {gs : List Gate} (ok : testRow t gs = true) : Complete t := by
  intro a b z h hf hn
  obtain ⟨⟨xl,xu⟩,⟨yl,yu⟩⟩ := coord_bound z (t.k:ℤ) (by exact_mod_cast hn) (by omega)
  let x := (z.re+(t.k:ℤ)).toNat
  let y := (z.im+(t.k:ℤ)).toNat
  have hx : x < width t := by unfold x width;omega
  have hy : y < width t := by unfold y width;omega
  have hz : z=point t x y := by ext <;> simp only [point,x,y] <;> omega
  rw [testRow,Bool.and_eq_true] at ok
  have s := readSpan ok.2 (Nat.zero_le y) (by omega)
  exact readScan h hf hx hz (by rw [Nat.testBit_two_pow_sub_one];exact decide_eq_true hx) ok.1 s

end Twin
