import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Lattice

noncomputable section
open scoped Classical
namespace EFC

variable (K : Type) [CommRing K]

private theorem parity_mul (x y : ℤ) :
    (if (x + y) % 2 = 0 then (1 : K) else -1) =
    (if x % 2 = 0 then (1 : K) else -1) * (if y % 2 = 0 then (1 : K) else -1) := by
  split_ifs <;> first | omega | ring

private theorem parity_neg (x : ℤ) :
    (if -x % 2 = 0 then (1 : K) else -1) = (if x % 2 = 0 then (1 : K) else -1) := by
  rw [show -x % 2 = x % 2 by omega]

theorem sign_add_left (a b c : L) : sign K (a + b) c = sign K a c * sign K b c := by
  simp only [sign, D_add_left, parity_mul]

theorem sign_add_right (a b c : L) : sign K a (b + c) = sign K a b * sign K a c := by
  simp only [sign, D_add_right, parity_mul]

theorem sign_neg_left (a b : L) : sign K (-a) b = sign K a b := by
  simp only [sign, D_neg_left, parity_neg]

theorem sign_neg_right (a b : L) : sign K a (-b) = sign K a b := by
  simp only [sign, D_neg_right, parity_neg]

theorem sign_sub_left (a b c : L) : sign K (a - b) c = sign K a c * sign K b c := by
  rw [sub_eq_add_neg, sign_add_left, sign_neg_left]

theorem sign_sub_right (a b c : L) : sign K a (b - c) = sign K a b * sign K a c := by
  rw [sub_eq_add_neg, sign_add_right, sign_neg_right]

theorem sign_self {a : L} (ha : Rt a) : sign K a a = -1 := by
  unfold Rt at ha
  norm_num [sign, ha]

theorem sign_sq (a b : L) : sign K a b * sign K a b = 1 := by
  unfold sign
  split <;> ring

theorem sign_odd {a b : L} (h : ip a b % 2 = 1) : sign K a b = -sign K b a := by
  unfold ip at h
  unfold sign
  split_ifs <;> first | omega | ring

theorem sign_even {a b : L} (h : ip a b % 2 = 0) : sign K a b = sign K b a := by
  unfold ip at h
  unfold sign
  split_ifs <;> first | omega | rfl

theorem sign_swap {a b : L} (ha : Rt a) (hb : Rt b) (hc : Rt (a + b)) : sign K a b = -sign K b a := by
  apply sign_odd
  rw [(rt_add_iff ha hb).mp hc]
  decide

theorem sign_mul_neg_add {a : L} (ha : Rt a) (b : L) : sign K a b * sign K (-a) (a + b) = -1 := by
  rw [sign_neg_left, sign_add_right, sign_self K ha, mul_left_comm, sign_sq, mul_one]

theorem sign_ne_zero [Nontrivial K] (a b : L) : sign K a b ≠ 0 := by
  unfold sign
  split <;> simp

end EFC
