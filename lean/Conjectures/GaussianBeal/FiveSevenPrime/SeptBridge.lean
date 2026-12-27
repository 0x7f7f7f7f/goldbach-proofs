import Conjectures.GaussianBeal.FiveSevenPrime.SeptCover
import Conjectures.GaussianBeal.FiveSevenPrime.SeptL0Done
import Conjectures.GaussianBeal.FiveSevenPrime.SeptL1Done
import Conjectures.GaussianBeal.FiveSevenPrime.SeptL2Done
import Conjectures.GaussianBeal.FiveSevenPrime.SeptL3Done
import Conjectures.GaussianBeal.FiveSevenPrime.GBLineCore
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.ZMod.Basic
namespace Sept
open GaussianBealOdd

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def val (p e : ℕ) (z : GaussianInt) : ℕ :=
  ((z.re + (e : ℤ) * z.im) % (p : ℤ)).toNat

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def offset (p e : ℕ) : ℕ :=
  p - ((1 + e) * 13307) % p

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
theorem reduce_pow {p e i j k : ℕ} (hp : 0 < p) (he : (e * e + 1) % p = 0)
    {a b c : GaussianInt} (h : a ^ i + b ^ j = c ^ k) :
    (val p e a ^ i + val p e b ^ j) % p = val p e c ^ k % p := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
  simp only [Nat.cast_add, Nat.cast_pow, cast_val hp he]
  simpa only [map_add, map_pow] using congrArg (evalHom he) h

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem val_natCast {p e x y : ℕ} (hp : 0 < p) {c : GaussianInt}
    (hx : c.re = (x : ℤ)) (hy : c.im = (y : ℤ)) :
    val p e c = (x + e * y) % p := by
  rw [val_eq hp, ← ZMod.val_natCast p]
  simp only [hx, hy, Int.cast_natCast, Nat.cast_add, Nat.cast_mul]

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
theorem passed {a b c : G} {m n : Nat} (s : Solution a b c 5 m n) (w : Small)
    (hx : b.re = w.x) (hy : b.im = w.y) (hm : w.m = m)
    (hr : -80 ≤ c.re) (hi : -80 ≤ c.im) :
    Pass w (c.re+80).toNat (c.im+80).toNat n := by
  intro p e hp he
  have pos : 0 < p := by omega
  letI : NeZero p := ⟨by omega⟩
  have ub : leftVal w p e = val p e b ^ m % p := by rw [leftVal,hm,val_natCast pos hx hy]
  have uc := val_shift_by (e:=e) (k:=80) pos hr hi
  refine ⟨val p e a, val_lt pos e a, ?_, ?_⟩
  · rw [ub,Nat.add_comm,← Nat.add_mod]
    have z := reduce_pow pos he s.eqn
    rw [uc] at z
    exact z
  · by_contra! h
    have both : IsCoprime (b^m) (c^n) := s.bc.pow_left.pow_right
    have zero (z : G) (k : ℕ) (hh : val p e z ^ k % p = 0) : evalHom he (z^k) = 0 := by
      rw [map_pow,← cast_val pos he,← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_of_mod_eq_zero hh
    have b0 := zero b m (ub ▸ h.1)
    have c0 := zero c n (by rw [uc];exact h.2)
    obtain ⟨u,v,eq⟩ := both.map (evalHom he)
    rw [b0,c0,mul_zero,mul_zero,zero_add] at eq
    have h1 := (ZMod.natCast_eq_zero_iff 1 p).mp (by simpa using eq.symm)
    exact (by omega : p ≠ 1) (Nat.eq_one_of_dvd_one h1)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem isEligible {n : Nat} (pn : n.Prime) (hn : 7 ≤ n) : eligible n = true := by
  have aux (l : Nat) (hl : l ≤ n-2) : spanB (fun t => n % t != 0) 2 l = true := by
    induction l with
    | zero => rfl
    | succ k ih =>
      rw [spanB,Bool.and_eq_true]
      refine ⟨?_,ih (by omega)⟩
      have : n % (2+k) ≠ 0 := by
        intro h
        rcases (Nat.dvd_prime pn).mp (Nat.dvd_of_mod_eq_zero h) with h|h <;> omega
      simp [this]
  simp [eligible,hn,aux _ le_rfl]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem exponent_lt {z k l : Nat} (hz : 2 ≤ z) (h : z^k < 2^l) : k < l := by
  by_contra! le
  exact (Nat.not_le_of_lt h) ((Nat.pow_le_pow_right (by decide : 0<2) le).trans
    (Nat.pow_le_pow_left hz _))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem obtainSmall {b : G} {m : Nat} (hm : 7 ≤ m) (pm : m.Prime)
    (hb : 2 ≤ N b) (hb' : N b ^ m < 2^88) (hs : 0 ≤ b.im ∧ b.im ≤ b.re) :
    ∃ bs ∈ groups, ∃ w ∈ bs, b.re = (w.x:ℤ) ∧ b.im = (w.y:ℤ) ∧ w.m = m ∧ w.idx < 672 := by
  have cm := readSpan coversAll (Nat.zero_le m) (exponent_lt hb hb')
  have bound : N b < 6400 := by
    by_contra! le
    have h := (Nat.pow_le_pow_left le 7).trans (Nat.pow_le_pow_right (by omega : 0<N b) hm)
    exact (Nat.not_le_of_lt hb') ((by decide : 2^88 ≤ (6400:Nat)^7).trans h)
  have hx : (b.re.natAbs:ℤ) = b.re := Int.natAbs_of_nonneg (hs.1.trans hs.2)
  have hy : (b.im.natAbs:ℤ) = b.im := Int.natAbs_of_nonneg hs.1
  have le : b.im.natAbs ≤ b.re.natAbs := by omega
  unfold N at hb hb' bound
  rw [GaussianInt.natAbs_norm_eq] at hb hb' bound
  have lt : b.re.natAbs < 80 := by
    by_contra! bad
    have := Nat.mul_le_mul bad bad
    omega
  simp only [covers,isEligible pm hm,Bool.not_true,Bool.false_or] at cm
  have row := readSpan cm (Nat.zero_le b.re.natAbs) lt
  have v := readSpan row (Nat.zero_le b.im.natAbs) (by omega)
  simp only [decide_eq_false (Nat.not_lt_of_le hb),decide_eq_false (Nat.not_le_of_lt hb'),
    Bool.false_or,List.any_eq_true] at v
  obtain ⟨bs,hbs,v⟩ := v
  obtain ⟨w,hw,x,y,e,i⟩ := readFlags (by omega : b.im.natAbs < 80) v
  exact ⟨bs,hbs,w,hw,by rw [x,hx],by rw [y,hy],e,i⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem sound : ∀ bs ∈ groups, Safe bs := by
  intro bs h
  simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact L0.safe
  · exact L1.safe
  · exact L2.safe
  · exact L3.safe

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem finite {a b c : G} {m n : Nat} (hm : 7 ≤ m) (hn : 7 ≤ n)
    (pm : m.Prime) (pn : n.Prime) (s : Solution a b c 5 m n)
    (hb : N b ^ m < 2^88) (hc : N c ^ n < 2^88) (hs : 0 ≤ b.im ∧ b.im ≤ b.re) : False := by
  have h := readSpan complete (Nat.zero_le n) (exponent_lt s.hc hc)
  simp only [enough,isEligible pn hn,Bool.not_true,Bool.false_or,
    Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨rle,rr⟩ := h
  rw [pow_mul,sq] at rr
  have box : N c < (radius n + 1)*(radius n + 1) := by
    by_contra! bad
    exact (Nat.not_le_of_lt hc) (rr.trans (Nat.pow_le_pow_left bad _))
  have lo := s.hc
  unfold N at box lo hc
  rw [GaussianInt.natAbs_norm_eq] at box lo hc
  have bound (z : ℤ) (bnd : z.natAbs*z.natAbs < (radius n+1)*(radius n+1)) :
      -80 ≤ z ∧ 80-radius n ≤ (z+80).toNat ∧ (z+80).toNat < 80-radius n+(2*radius n+1) ∧
      distance (z+80).toNat = z.natAbs := by
    have : z.natAbs ≤ radius n := by
      by_contra! bad
      exact (Nat.not_le_of_lt bnd) (Nat.mul_le_mul bad bad)
    unfold distance
    omega
  obtain ⟨xr,xl,xu,xd⟩ := bound c.re (by omega)
  obtain ⟨yr,yl,yu,yd⟩ := bound c.im (by omega)
  obtain ⟨bs,hbs,w,mem,hx,hy,em,idx⟩ := obtainSmall hm pm s.hb hb hs
  obtain ⟨xx,yy⟩ := sound bs hbs w mem _ _ n idx (exponent_lt lo hc) (isEligible pn hn)
    xl xu yl yu (by rw [xd,yd,sq,sq]; exact lo) (by rw [xd,yd,sq,sq];exact hc)
    (passed s w hx hy em xr yr)
  have same : b = c := by ext <;> omega
  have un := s.bc.isUnit_of_dvd (show b ∣ c by rw [same])
  exact ((nontrivial_iff b).mp s.hb).2 un

end Sept
