import Conjectures.GaussianBeal.CubeFiveFive.TwinBounds

namespace G355M
open GaussianBealOdd G355F

private def mask (j : ℕ) : ℕ :=
  if j = 0 then 5939851591734510224131
  else if j = 1 then 605071724419358289561601
  else if j = 2 then 21326741992218009600001
  else 1218370552615621556831281

private def rem9 (a : ℤ) := (a % 9).toNat

private def hit (j x y : ℕ) : Bool := ((mask j >>> (x+9*y)) % 2 == 1)

private def stamp (j : ℕ) (a : G) : Bool := hit j (rem9 a.re) (rem9 a.im)

-- Use 8 for -1 modulo 9, keeping the hot path entirely in natural arithmetic.
-- p+iq represents d² and r+is represents b(b+d).
def good (j : ℕ) (d : G) (x y : ℕ) : Bool :=
  let u := rem9 d.re
  let v := rem9 d.im
  let p := u*u + 8*v*v
  let q := 2*u*v
  let r := x*(x+u) + 8*y*(y+v)
  let s := x*(y+v) + y*(x+u)
  hit j ((p*p+5*r*(p+r)+8*(q*q+5*s*(q+s))) % 9)
    ((2*p*q+5*(s*(p+r)+r*(q+s))) % 9)

private theorem rem9_val (x : ℤ) : rem9 x = (x : ZMod 9).val := by
  exact congrArg Int.toNat (ZMod.val_intCast (n := 9) x).symm |>.trans (Int.toNat_natCast _)

private theorem rem9_cast (x : ℤ) : (rem9 x : ZMod 9) = x := by
  rw [rem9_val, ZMod.natCast_zmod_val]

private theorem rem9_lt (x : ℤ) : rem9 x < 9 := by
  rw [rem9_val]
  exact ZMod.val_lt _

set_option maxHeartbeats 2000000 in
private theorem good_eval (j : ℕ) (b d : G) :
    good j d (rem9 b.re) (rem9 b.im) = stamp j (fifthFactor (b+d) (-b)) := by
  unfold good stamp fifthFactor
  dsimp only
  congr 1
  all_goals
    rw [← ZMod.val_natCast]
    conv_rhs => rw [rem9_val]
    apply congrArg ZMod.val
    simp only [show (4:ℕ) = 2+2 by rfl, pow_add, sq,
      Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat,
      Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_sub, Zsqrtd.im_sub,
      Zsqrtd.re_add, Zsqrtd.im_add,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, rem9_cast,
      Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_neg, Int.cast_zero,
      Int.cast_one, Int.cast_ofNat]
    rw [show (8 : ZMod 9) = -1 by decide]
    ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem table : ∀ (j : Fin 4) (x y : Fin 9),
    stamp j.val (div5 j.val * (⟨x.val,y.val⟩ : G)^3) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem cubic (j : ℕ) (z : G) (hj : j < 4) :
    stamp j (div5 j * z^3) = true := by
  let w : G := ⟨rem9 z.re, rem9 z.im⟩
  suffices h : stamp j (div5 j * z^3) = stamp j (div5 j * w^3) from
    h.trans (table ⟨j,hj⟩ ⟨_,rem9_lt z.re⟩ ⟨_,rem9_lt z.im⟩)
  unfold stamp
  congr 1
  all_goals
    rw [rem9_val, rem9_val]
    apply congrArg ZMod.val
    simp only [show (3:ℕ) = 2+1 by rfl, pow_succ, pow_zero,
      Zsqrtd.re_mul, Zsqrtd.im_mul, w, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, rem9_cast]

theorem good_of_factor {j : ℕ} {b d z : G} (hj : j < 4)
    (h : fifthFactor (b+d) (-b) = div5 j * z^3) :
    good j d (b.re % 9).toNat (b.im % 9).toNat = true := by
  change good j d (rem9 b.re) (rem9 b.im) = true
  rw [good_eval, h]
  exact cubic j z hj

end G355M
