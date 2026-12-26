import Conjectures.GaussianBeal.ResidualSeventeen.Base
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Coprime.Basic


namespace G34

def val (p e : ℕ) (z : GaussianInt) : ℕ :=
  ((z.re + (e : ℤ) * z.im) % (p : ℤ)).toNat

def offset (p e : ℕ) : ℕ :=
  p - ((1 + e) * 13307) % p

theorem val_eq {p : ℕ} (hp : 0 < p) (e : ℕ) (z : GaussianInt) :
    val p e z = ((z.re : ZMod p) + (e : ZMod p) * (z.im : ZMod p)).val := by
  let : NeZero p := ⟨Nat.ne_of_gt hp⟩
  unfold val
  rw [← ZMod.val_intCast (n := p)]
  simp only [Int.toNat_natCast, Int.cast_add, Int.cast_mul, Int.cast_natCast]

theorem val_lt {p : ℕ} (hp : 0 < p) (e : ℕ) (z : GaussianInt) :
    val p e z < p := by
  let : NeZero p := ⟨Nat.ne_of_gt hp⟩
  rw [val_eq hp]
  exact ZMod.val_lt _

def evalHom {p e : ℕ} (he : (e * e + 1) % p = 0) : GaussianInt →+* ZMod p :=
  Zsqrtd.lift ⟨(e : ZMod p), by
    rw [Int.cast_neg, Int.cast_one, eq_neg_iff_add_eq_zero]
    have hz := (ZMod.natCast_eq_zero_iff (e * e + 1) p).mpr (Nat.dvd_of_mod_eq_zero he)
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hz⟩

theorem cast_val {p e : ℕ} (hp : 0 < p) (he : (e * e + 1) % p = 0)
    (z : GaussianInt) : (val p e z : ZMod p) = evalHom he z := by
  let : NeZero p := ⟨Nat.ne_of_gt hp⟩
  rw [val_eq hp, ZMod.natCast_zmod_val, mul_comm (e : ZMod p)]; rfl

theorem reduce_pow {p e i j k : ℕ} (hp : 0 < p) (he : (e * e + 1) % p = 0)
    {a b c : GaussianInt} (h : a ^ i + b ^ j = c ^ k) :
    (val p e a ^ i + val p e b ^ j) % p = val p e c ^ k % p := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
  simp only [Nat.cast_add, Nat.cast_pow, cast_val hp he]
  simpa only [map_add, map_pow] using congrArg (evalHom he) h

theorem reduce {p e : ℕ} (hp : 0 < p) (he : (e * e + 1) % p = 0)
    {a b c : GaussianInt} (h : a ^ 3 + b ^ 5 = c ^ 19) :
    (val p e a ^ 3 + val p e b ^ 5) % p = val p e c ^ 19 % p :=
  reduce_pow hp he h

theorem val_natCast {p e x y : ℕ} (hp : 0 < p) {c : GaussianInt}
    (hx : c.re = (x : ℤ)) (hy : c.im = (y : ℤ)) :
    val p e c = (x + e * y) % p := by
  rw [val_eq hp, ← ZMod.val_natCast p]
  simp only [hx, hy, Int.cast_natCast, Nat.cast_add, Nat.cast_mul]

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

theorem val_shift {p e : ℕ} (hp : 0 < p) {b : GaussianInt}
    (hr : -13307 ≤ b.re) (hi : -13307 ≤ b.im) :
    val p e b = ((b.re + 13307).toNat + e * (b.im + 13307).toNat + offset p e) % p :=
  val_shift_by (e := e) (k := 13307) hp hr hi

end G34


namespace G34

private theorem coord_le {x m t : ℕ}
    (hx : x * x ≤ m) (hm : m < (t + 1) * (t + 1)) : x ≤ t := by
  apply Nat.le_of_not_lt
  intro h
  have h' : t + 1 ≤ x := h
  exact (Nat.not_lt_of_ge ((Nat.mul_le_mul h' h').trans hx)) hm

private theorem signed_coord {z : ℤ}
    (h : z.natAbs * z.natAbs ≤ 177101353) :
    -13307 ≤ z ∧ z ≤ 13307 := by
  have ha : z.natAbs ≤ 13307 := coord_le h (by decide)
  have hz : (z.natAbs : ℤ) ≤ 13307 := Int.ofNat_le.mpr ha
  rcases le_total 0 z with h0 | h0
  · rw [Int.natAbs_of_nonneg h0] at hz
    exact ⟨le_trans (by decide) h0, hz⟩
  · rw [← Int.natAbs_neg z, Int.natAbs_of_nonneg (neg_nonneg.mpr h0)] at hz
    have hn := neg_le_neg hz
    rw [neg_neg] at hn
    exact ⟨hn, le_trans h0 (by decide)⟩

theorem b_box {b : GaussianInt} (hb : b.norm.natAbs ≤ 177101353) :
    -13307 ≤ b.re ∧ b.re ≤ 13307 ∧ -13307 ≤ b.im ∧ b.im ≤ 13307 := by
  rw [GaussianInt.natAbs_norm_eq] at hb
  have hr := signed_coord (z := b.re) ((Nat.le_add_right _ _).trans hb)
  have hi := signed_coord (z := b.im) ((Nat.le_add_left _ _).trans hb)
  exact ⟨hr.1, hr.2, hi⟩

theorem c_box {c : GaussianInt} (hlo : 2 ≤ c.norm.natAbs)
    (hhi : c.norm.natAbs ≤ 226) (hs : 0 ≤ c.im ∧ c.im ≤ c.re) :
    ∃ x y : ℕ, x ≤ 15 ∧ y ≤ x ∧ 2 ≤ x*x+y*y ∧ x*x+y*y ≤ 226 ∧
      c.re = (x : ℤ) ∧ c.im = (y : ℤ) := by
  rw [GaussianInt.natAbs_norm_eq] at hlo hhi
  have hx : (c.re.natAbs : ℤ) = c.re := Int.natAbs_of_nonneg (hs.1.trans hs.2)
  have hy : (c.im.natAbs : ℤ) = c.im := Int.natAbs_of_nonneg hs.1
  refine ⟨c.re.natAbs, c.im.natAbs, ?_, ?_, hlo, hhi, hx.symm, hy.symm⟩
  · exact coord_le ((Nat.le_add_right _ _).trans hhi) (by decide)
  · apply Int.ofNat_le.mp
    rw [hy, hx]
    exact hs.2

theorem forbid {b c : GaussianInt} (hlo : 2 ≤ c.norm.natAbs)
    (hc : IsCoprime b c) (h : c ∣ b) : False := by
  have hu : IsUnit c := hc.symm.isUnit_of_dvd h
  have hn : c.norm.natAbs = 1 := Zsqrtd.norm_eq_one_iff.mpr hu
  rw [hn] at hlo
  exact (by decide : ¬ (2 : ℕ) ≤ 1) hlo

theorem block {b c : GaussianInt} (hc : IsCoprime b c)
    (hlo : 2 ≤ c.norm.natAbs) (u v : ℤ)
    (h1 : b.re = c.re*u - c.im*v) (h2 : b.im = c.re*v + c.im*u) : False := by
  apply forbid hlo hc
  refine ⟨(⟨u, v⟩ : GaussianInt), ?_⟩
  apply Zsqrtd.ext
  · change b.re = c.re * u + (-1 : ℤ) * c.im * v
    rw [neg_one_mul, neg_mul, ← sub_eq_add_neg]
    exact h1
  · exact h2

end G34

namespace G34
def Costs (x y : Nat) (t : Nat × Nat) : Prop :=
  ∃ u v : ℤ, (t.1 : ℤ)-13307 = (x : ℤ)*u-(y : ℤ)*v ∧
    (t.2 : ℤ)-13307 = (x : ℤ)*v+(y : ℤ)*u

def Shut (d : Nat) (q : Nat × Nat) : Prop :=
  ∀ i j : Nat, i < 26615 → j < 26615 → Survive q.1 q.2 d i j →
    Costs q.1 q.2 (i,j)

theorem finish {x y d : Nat} {l : List (Nat × Nat)}
    (h : Classified x y d l) (ok : ∀ t ∈ l, Costs x y t) :
    Shut d (x,y) :=
  fun i j hi hj hs => ok _ (h i j hi hj hs)

theorem sector {q : Nat × Nat} {l : List (Nat × Nat)} {d : Nat}
    (h : Shut d q) (hh : ∀ t ∈ l, Shut d t) :
    ∀ t ∈ q::l, Shut d t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|ht
  · exact h
  · exact hh t ht

theorem excluded {a b c : GaussianInt} {x y d : Nat}
    (hx : c.re = x) (hy : c.im = y) (hb : b.norm.natAbs ≤ 177101353)
    (hl : 2 ≤ c.norm.natAbs) (cop : IsCoprime b c)
    (hs : Shut d (x,y)) : a ^ 3 + b ^ 5 ≠ c ^ d := by
  intro he
  obtain ⟨hr,hr',hi,hi'⟩ := b_box hb
  let i := (b.re+13307).toNat
  let j := (b.im+13307).toNat
  have surv : Survive x y d i j := by
    intro p e hp h
    refine ⟨val p e a, val_lt hp e a, ?_⟩
    have eq := reduce_pow hp h he
    rw [val_natCast hp hx hy,val_shift hp hr hi] at eq
    exact eq
  obtain ⟨u,v,hu,hv⟩ := hs i j (by unfold i; omega) (by unfold j; omega) surv
  change (i : ℤ)-13307 = (x : ℤ)*u-(y : ℤ)*v at hu
  change (j : ℤ)-13307 = (x : ℤ)*v+(y : ℤ)*u at hv
  refine block cop hl u v ?_ ?_
  · rw [hx,hy]
    unfold i at hu
    omega
  · rw [hx,hy]
    unfold j at hv
    omega
end G34
