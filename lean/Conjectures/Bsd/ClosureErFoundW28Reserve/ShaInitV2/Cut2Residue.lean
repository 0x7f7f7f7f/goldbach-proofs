import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut2Growth

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Adapted from openai/math, RankCircuits.NSA.{Coefficient,Residue},
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section
namespace Conjectures.Bsd.ShaInitialV2.W1.Scale
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaInitialV2.W2
open Growth

variable {G : Scale} {x y : Hy ℝ}

abbrev res (G : Scale) (x : Hy ℝ) : G.R := ScaleExt.res G x

theorem coefficient_surj (hx : G.Mod x) : ∃ z ∈ G.coefficient, G.EqMod x z :=
  ScaleExt.coefficient_surj hx

theorem std_mem (G : Scale) (x : ℝ) : std x ∈ G.coefficient := ScaleExt.std_mem G x
theorem mod_mem (h : x ∈ G.coefficient) : G.Mod x := ScaleExt.mod_mem h
theorem nontiny_mem (h : x ∈ G.coefficient) (hx : x ≠ 0) : ¬ G.Tiny x :=
  ScaleExt.nontiny_mem h hx

theorem R.val_injective : Function.Injective (val : G.R → _) := fun _ _ => Subtype.ext
theorem R.mod (z : G.R) : G.Mod z.val := mod_mem z.property

namespace R

@[simp] theorem val_zero :
    (0 : G.R).val = 0 := rfl
@[simp] theorem val_one :
    (1 : G.R).val = 1 := rfl
@[simp] theorem val_ofNat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : G.R).val = ofNat(n) := rfl
@[simp] theorem val_natCast (n : ℕ) :
    (↑n : G.R).val = ↑n := rfl
@[simp] theorem val_intCast (n : ℤ) :
    (↑n : G.R).val = ↑n := rfl
@[simp] theorem val_ratCast (n : ℚ) :
    (↑n : G.R).val = ↑n := rfl
@[simp] theorem val_add (x y : G.R) :
    (x+y : G.R).val = x.val+y.val := rfl
@[simp] theorem val_mul (x y : G.R) :
    (x*y : G.R).val = x.val*y.val := rfl
@[simp] theorem val_sub (x y : G.R) :
    (x-y : G.R).val = x.val-y.val := rfl
@[simp] theorem val_div (x y : G.R) :
    (x/y : G.R).val = x.val/y.val := rfl
@[simp] theorem val_neg (x : G.R) :
    (-x : G.R).val = -x.val := rfl
@[simp] theorem val_inv (x : G.R) :
    (x⁻¹ : G.R).val = x.val⁻¹ := rfl
@[simp] theorem val_pow (x : G.R) (n : ℕ) :
    (x^n : G.R).val = x.val^n := rfl
@[simp] theorem val_zpow (x : G.R) (n : ℤ) :
    (x^n : G.R).val = x.val^n := rfl
@[simp] theorem val_max (x y : G.R) :
    (max x y : G.R).val = max x.val y.val := rfl
@[simp] theorem val_min (x y : G.R) :
    (min x y : G.R).val = min x.val y.val := rfl
@[simp] theorem val_abs (x : G.R) :
    (|x| : G.R).val = |x.val| := rfl

@[simp] theorem val_eq {x y : G.R} : x.val = y.val ↔ x = y :=
  val_injective.eq_iff
@[simp] theorem val_le {x y : G.R} : x.val ≤ y.val ↔ x ≤ y := .rfl
@[simp] theorem val_lt {x y : G.R} : x.val < y.val ↔ x < y := .rfl

theorem gap (x y : G.R) :
    x.val ≠ y.val → ¬ G.Tiny (x.val-y.val) :=
  fun h => nontiny_mem (x-y).property (sub_ne_zero.mpr h)

theorem eq_iff {x y : G.R} : x = y ↔ G.EqMod x.val y.val := by
  constructor
  · rintro rfl
    exact AlmostEq.refl _
  · exact fun h => val_eq.mp (Classical.byContradiction fun e => gap x y e h)

theorem le_iff {x y : G.R} : x ≤ y ↔ G.LeMod x.val y.val :=
  by
    rw [← val_le]
    change x.val ≤ y.val ↔ Growth.AlmostLE G.v x.val y.val
    exact ⟨Growth.AlmostLE.of_le, fun h => h.le_of_gap fun e =>
      (val_eq (x:=x) (y:=y)).mpr ((eq_iff (x:=x) (y:=y)).mpr e)⟩

theorem lt_iff {x y : G.R} : x < y ↔ ¬ G.LeMod y.val x.val := by
  rw [← le_iff, not_le]

end R

theorem res_approx (hx : G.Mod x) : G.EqMod x (G.res x).val := ScaleExt.res_approx hx

@[simp] theorem res_val (x : G.R) : G.res x.val = x := ScaleExt.res_val x

@[simp] theorem val_ofReal (x : ℝ) : (G.ofReal x).val = std x := rfl

@[simp] theorem res_std (x : ℝ) : G.res (std x) = G.ofReal x := res_val (G.ofReal x)


@[simp] theorem res_zero : G.res 0 = 0 := res_val (0 : G.R)
@[simp] theorem res_one : G.res 1 = 1 := res_val (1 : G.R)
@[simp] theorem res_natCast (n : ℕ) : G.res n = n := res_val (n : G.R)
@[simp] theorem res_intCast (n : ℤ) : G.res n = n := res_val (n : G.R)
@[simp] theorem res_ratCast (n : ℚ) : G.res n = n := res_val (n : G.R)
@[simp] theorem res_ofNat (n : ℕ) [n.AtLeastTwo] :
    G.res (ofNat(n)) = ofNat(n) := res_val (ofNat(n) : G.R)


theorem res_eq_iff (hx : G.Mod x) (hy : G.Mod y) :
    G.res x = G.res y ↔ G.EqMod x y :=
  R.eq_iff.trans (AlmostEq.congr (res_approx hx) (res_approx hy)).symm

theorem res_le_iff (hx : G.Mod x) (hy : G.Mod y) :
    G.res x ≤ G.res y ↔ G.LeMod x y :=
  R.le_iff.trans (AlmostEq.congr_le (res_approx hx) (res_approx hy)).symm

theorem res_eq {z : G.R} (h : G.EqMod x z.val) : G.res x = z :=
  R.eq_iff.mpr (AlmostEq.trans (AlmostEq.symm (res_approx (AlmostEq.bounded h z.mod))) h)

theorem res_of_not_mod (h : ¬ G.Mod x) : G.res x = 0 := by
  unfold res ScaleExt.res
  exact dite_eq_right h

theorem res_neg (x : Hy ℝ) : G.res (-x) = -G.res x := by
  by_cases h : G.Mod x
  · exact res_eq (AlmostEq.neg (res_approx h))
  · have hn : ¬ G.Mod (-x) := fun hn => h (by simpa using ScaleExt.mod_neg hn)
    rw [res_of_not_mod hn, res_of_not_mod h, neg_zero]

theorem res_add (hx : G.Mod x) (hy : G.Mod y) : G.res (x+y) = G.res x + G.res y :=
  res_eq (AlmostEq.add (res_approx hx) (res_approx hy))

theorem res_sub (hx : G.Mod x) (hy : G.Mod y) : G.res (x-y) = G.res x - G.res y :=
  res_eq (AlmostEq.sub (res_approx hx) (res_approx hy))

theorem res_max (hx : G.Mod x) (hy : G.Mod y) : G.res (max x y) = max (G.res x) (G.res y) :=
  res_eq (AlmostEq.max (res_approx hx) (res_approx hy))

theorem res_min (hx : G.Mod x) (hy : G.Mod y) : G.res (min x y) = min (G.res x) (G.res y) :=
  res_eq (AlmostEq.min (res_approx hx) (res_approx hy))

theorem res_abs (hx : G.Mod x) : G.res |x| = |G.res x| :=
  res_eq (AlmostEq.abs (res_approx hx))

theorem res_mul (hx : G.Mod x) (hy : G.Mod y) : G.res (x*y) = G.res x * G.res y :=
  res_eq (AlmostEq.mul (res_approx hx) (res_approx hy) hx hy)

theorem res_pow (hx : G.Mod x) (n : ℕ) : G.res (x^n) = G.res x ^ n :=
  res_eq (AlmostEq.pow (res_approx hx) hx n)

theorem res_inv (hx : G.Mod x) (h : ¬ G.Tiny x) : G.res x⁻¹ = (G.res x)⁻¹ := by
  have hn : x ≠ 0 := (not_not.mp (show ¬ ¬ Growth.Grow G.v 1 x from h)).nonzero one_ne_zero
  apply eq_inv_of_mul_eq_one_left
  rw [← res_mul (ScaleExt.mod_inv_of_nontiny h) hx, inv_mul_cancel₀ hn, res_one]

theorem res_div (hx : G.Mod x) (hy : G.Mod y) (h : ¬ G.Tiny y) :
    G.res (x/y) = G.res x / G.res y := by
  rw [div_eq_mul_inv, div_eq_mul_inv, res_mul hx (ScaleExt.mod_inv_of_nontiny h), res_inv hy h]

end Conjectures.Bsd.ShaInitialV2.W1.Scale
