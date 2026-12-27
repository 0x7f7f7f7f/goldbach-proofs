import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2aNsaResidue
/- Adapted from openai/math, RankCircuits.NSA.{Coefficient,Residue},
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section
namespace Conjectures.Bsd.ShaInitialV2.W1.Scale
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaInitialV2.W2
open Growth

variable {G : Scale} {x y : Hy ℝ}

abbrev res (G : Scale) (x : Hy ℝ) : G.R := ScaleExt.res G x

theorem R.val_injective : Function.Injective (val : G.R → _) := fun _ _ => Subtype.ext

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

end R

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

end Conjectures.Bsd.ShaInitialV2.W1.Scale
