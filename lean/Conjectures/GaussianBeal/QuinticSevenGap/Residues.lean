import Conjectures.GaussianBeal.QuinticSevenGap.ResiduesCert
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

namespace QSG
open Res

private theorem negCast {p : ℕ} (hp : 0 < p) :
    ((p-1 : ℕ) : ZMod p) = -1 := by
  rw [Nat.cast_sub hp, ZMod.natCast_self, Nat.cast_one, zero_sub]

set_option maxHeartbeats 2000000 in
private theorem parts3 {p x y : ℕ} (hp : 0 < p) {z : GaussianInt}
    (hx : (x : ZMod p) = z.re) (hy : (y : ZMod p) = z.im) :
    (↑(r3 p x y) : ZMod p) = (z^3).re ∧
    (↑(p-1 : ℕ) : ZMod p) * (↑(r3 p y x) : ZMod p) = (z^3).im := by
  rw [show z^3 = z*(z*z) by ring]
  simp only [r3, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, negCast hp,
    hx, hy, Zsqrtd.re_mul, Zsqrtd.im_mul, Int.cast_add, Int.cast_mul,
    Int.cast_neg, Int.cast_one]
  constructor <;> ring

set_option maxHeartbeats 2000000 in
private theorem parts5 {p x y : ℕ} (hp : 0 < p) {z : GaussianInt}
    (hx : (x : ZMod p) = z.re) (hy : (y : ZMod p) = z.im) :
    (↑(r5 p x y) : ZMod p) = (z^5).re ∧
    (↑(r5 p y x) : ZMod p) = (z^5).im := by
  rw [show z^5 = z*((z*z)*(z*z)) by ring]
  simp only [r5, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, negCast hp,
    hx, hy, Zsqrtd.re_mul, Zsqrtd.im_mul, Int.cast_add, Int.cast_mul,
    Int.cast_neg, Int.cast_one]
  constructor <;> ring

set_option maxHeartbeats 2000000 in
private theorem parts7 {p x y : ℕ} (hp : 0 < p) {z : GaussianInt}
    (hx : (x : ZMod p) = z.re) (hy : (y : ZMod p) = z.im) :
    (↑(r7 p x y) : ZMod p) = (z^7).re ∧
    (↑(p-1 : ℕ) : ZMod p) * (↑(r7 p y x) : ZMod p) = (z^7).im := by
  rw [show z^7 = (z*(z*z))*((z*z)*(z*z)) by ring]
  simp only [r7, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, negCast hp,
    hx, hy, Zsqrtd.re_mul, Zsqrtd.im_mul, Int.cast_add, Int.cast_mul,
    Int.cast_neg, Int.cast_one]
  constructor <;> ring

private theorem covered {p m i j x y u v : ℕ} (hp : 0 < p)
    {a b c : GaussianInt} {f : ℕ → ℕ → List (ℕ × ℕ)}
    (h : tableOK p m f = true)
    (hi : i < p) (hj : j < p) (hx : x < p) (hy : y < p) (hu : u < p) (hv : v < p)
    (ai : (i : ZMod p) = a.re) (aj : (j : ZMod p) = a.im)
    (bu : (u : ZMod p) = b.re) (bv : (v : ZMod p) = b.im)
    (cx : (x : ZMod p) = c.re) (cy : (y : ZMod p) = c.im)
    (he : a^3+b^5=c^7) :
    ((u+13307) % p, (v+13307) % p) ∈ f x y := by
  apply certified h hx hy hu hv hi hj
  have he' : a^3 = c^7-b^5 := by rw [← he, add_sub_cancel_right]
  obtain ⟨ar, al⟩ := parts3 hp ai aj
  obtain ⟨br, bl⟩ := parts5 hp bu bv
  obtain ⟨cr, cl⟩ := parts7 hp cx cy
  unfold cube delta key
  refine congrArg₂ Nat.add ?_ (congrArg (Nat.mul p) ?_)
  · apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
    rw [Nat.cast_add, Nat.cast_mul, negCast hp, ar, cr, br, he', Zsqrtd.re_sub,
        Int.cast_sub, neg_one_mul, sub_eq_add_neg]
  · apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, mul_add, al, cl, bl, negCast hp,
        he', Zsqrtd.im_sub, Int.cast_sub, neg_one_mul, sub_eq_add_neg]

private theorem shifted {p : ℕ} [NeZero p] {v : ℤ} (hv : -13307 ≤ v) :
    ((v : ZMod p).val + 13307) % p = (v+13307).toNat % p := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
  have h : 0 ≤ v+13307 := by omega
  rw [Nat.cast_add, ZMod.natCast_zmod_val, ← Int.cast_natCast (v+13307).toNat,
    Int.toNat_of_nonneg h, Int.cast_add, Int.cast_ofNat, Nat.cast_ofNat]

private theorem fromTable {p m : ℕ} (hp : 0 < p)
    {a b c : GaussianInt} {x y : ℕ} {f : ℕ → ℕ → List (ℕ × ℕ)}
    (h : tableOK p m f = true) (hx : c.re = (x : ℤ)) (hy : c.im = (y : ℤ))
    (hr : -13307 ≤ b.re) (hi : -13307 ≤ b.im) (he : a^3+b^5=c^7) :
    ((b.re+13307).toNat % p, (b.im+13307).toNat % p) ∈ f (x % p) (y % p) := by
  letI : NeZero p := ⟨hp.ne'⟩
  have cx : ((x % p : ℕ) : ZMod p) = c.re := by
    rw [ZMod.natCast_mod, hx, Int.cast_natCast]
  have cy : ((y % p : ℕ) : ZMod p) = c.im := by
    rw [ZMod.natCast_mod, hy, Int.cast_natCast]
  rw [← shifted hr, ← shifted hi]
  exact covered hp h (ZMod.val_lt (a.re : ZMod p)) (ZMod.val_lt (a.im : ZMod p))
    (Nat.mod_lt x hp) (Nat.mod_lt y hp)
    (ZMod.val_lt (b.re : ZMod p)) (ZMod.val_lt (b.im : ZMod p))
    (ZMod.natCast_zmod_val _) (ZMod.natCast_zmod_val _)
    (ZMod.natCast_zmod_val _) (ZMod.natCast_zmod_val _) cx cy he

theorem residues {a b c : GaussianInt} {x y : Nat} (hx : c.re = (x : Int))
    (hy : c.im = (y : Int)) (hB : b.norm.natAbs ≤ 177101353)
    (he : a ^ 3 + b ^ 5 = c ^ 7) :
    ((b.re + 13307).toNat % 9, (b.im + 13307).toNat % 9) ∈ l9 x y ∧
    ((b.re + 13307).toNat % 13, (b.im + 13307).toNat % 13) ∈ l13 x y := by
  obtain ⟨hr, _, hi, _⟩ := G33.b_box hB
  exact ⟨fromTable (by decide : 0 < 9) cert9 hx hy hr hi he,
         fromTable (by decide : 0 < 13) cert13 hx hy hr hi he⟩

end QSG
