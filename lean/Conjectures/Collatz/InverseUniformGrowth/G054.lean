import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
section
 



noncomputable section

namespace Ternary.Bidirectional

 
def OrderThree (v : ℕ) (A : ℤ) : Prop :=
  ∃ a : ℤ, A = 3 ^ v * a ∧ ¬ 3 ∣ a


 
def TwoCeiling (D : ℕ) (n : ℤ) : Prop :=
  n ≠ 0 → ∀ k : ℕ, (2 : ℤ) ^ k ∣ n → k ≤ D

 
def cross (r s : ℕ) (A B : ℤ) : ℤ := 3 ^ r * B - 3 ^ s * A

variable {k r s v w D : ℕ} {u A B a b n : ℤ}

theorem order_three_iff :
    OrderThree v A ↔ (3 : ℤ) ^ v ∣ A ∧ ¬ (3 : ℤ) ^ (v + 1) ∣ A := by
  constructor
  · rintro ⟨a, ha, h3⟩
    refine ⟨⟨a, ha⟩, ?_⟩
    intro h
    rw [ha, pow_succ] at h
    exact h3 (Int.dvd_of_mul_dvd_mul_left (by positivity) h)
  · rintro ⟨⟨a, ha⟩, h⟩
    refine ⟨a, ha, ?_⟩
    rintro ⟨b, hb⟩
    apply h
    exact ⟨b, by rw [ha, hb, pow_succ, mul_assoc]⟩

theorem order_zero : OrderThree 0 A ↔ ¬ 3 ∣ A := by
  simp [OrderThree]


 
theorem cross_dvd (ha : 3 ^ r * u ≡ A [ZMOD (2 : ℤ) ^ k])
    (hb : 3 ^ s * u ≡ B [ZMOD (2 : ℤ) ^ k]) :
    (2 : ℤ) ^ k ∣ cross r s A B := by
  have h₁ := ha.mul_left (3 ^ s)
  have h₂ := hb.mul_left (3 ^ r)
  rw [mul_left_comm] at h₁
  exact Int.modEq_iff_dvd.mp (h₁.symm.trans h₂)

theorem zero_of_small (hd : (2 : ℤ) ^ k ∣ n) (hs : |n| < (2 : ℤ) ^ k) : n = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  have he : (n.natAbs : ℤ) < (((2 : ℤ) ^ k).natAbs : ℤ) := by
    rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ k)]
    exact hs
  exact_mod_cast he

theorem zero_of_ceiling (hd : (2 : ℤ) ^ k ∣ n) (hc : TwoCeiling D n) (hk : D < k) :
    n = 0 := by
  by_contra hn
  exact (not_le_of_gt hk) (hc hn k hd)

 
theorem exponent_gap (he : (3 : ℤ) ^ r * b = 3 ^ s * a) (hlt : r < s) : 3 ∣ b := by
  have hd : b = 3 ^ (s - r) * a := by
    apply mul_left_cancel₀ (by positivity : (3 : ℤ) ^ r ≠ 0)
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hlt.le]
    exact he
  rw [hd]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.ne_of_gt (Nat.sub_pos_of_lt hlt))) _

theorem primitive_equal (ha : ¬ 3 ∣ a) (hb : ¬ 3 ∣ b)
    (he : (3 : ℤ) ^ r * b = 3 ^ s * a) : r = s ∧ a = b := by
  have hrs : r = s :=
    le_antisymm (not_lt.mp (fun h => ha (exponent_gap he.symm h)))
      (not_lt.mp (fun h => hb (exponent_gap he h)))
  subst s
  exact ⟨rfl, mul_left_cancel₀ (by positivity : (3 : ℤ) ^ r ≠ 0) he.symm⟩


 
theorem order_balance (ha : OrderThree v A) (hb : OrderThree w B)
    (he : cross r s A B = 0) : r + w = s + v := by
  obtain ⟨a, ha, h3a⟩ := ha
  obtain ⟨b, hb, h3b⟩ := hb
  have h : (3 : ℤ) ^ (r + w) * b = 3 ^ (s + v) * a := by
    rw [pow_add, pow_add, mul_assoc, mul_assoc, ← ha, ← hb]
    exact sub_eq_zero.mp he
  exact (primitive_equal h3a h3b h).1

theorem same_order (ha : OrderThree v A) (hb : OrderThree v B)
    (he : cross r s A B = 0) : r = s ∧ A = B := by
  have hrs := Nat.add_right_cancel (order_balance ha hb he)
  subst s
  exact ⟨rfl, mul_left_cancel₀ (by positivity : (3 : ℤ) ^ r ≠ 0) (sub_eq_zero.mp he).symm⟩

 
theorem recover_small (ha : 3 ^ r * u ≡ A [ZMOD (2 : ℤ) ^ k])
    (hb : 3 ^ s * u ≡ B [ZMOD (2 : ℤ) ^ k])
    (hA : OrderThree v A) (hB : OrderThree v B)
    (hs : |(3 : ℤ) ^ r * B - 3 ^ s * A| < 2 ^ k) :
    r = s ∧ A = B :=
  same_order hA hB (zero_of_small (cross_dvd ha hb) hs)


 
theorem recover_ceiling (ha : 3 ^ r * u ≡ A [ZMOD (2 : ℤ) ^ k])
    (hb : 3 ^ s * u ≡ B [ZMOD (2 : ℤ) ^ k])
    (hA : OrderThree v A) (hB : OrderThree v B)
    (hc : TwoCeiling D (cross r s A B)) (hk : D < k) :
    r = s ∧ A = B :=
  same_order hA hB (zero_of_ceiling (cross_dvd ha hb) hc hk)

theorem recover_primitive (ha : 3 ^ r * u ≡ A [ZMOD (2 : ℤ) ^ k])
    (hb : 3 ^ s * u ≡ B [ZMOD (2 : ℤ) ^ k])
    (hA : ¬ 3 ∣ A) (hB : ¬ 3 ∣ B)
    (hs : |(3 : ℤ) ^ r * B - 3 ^ s * A| < 2 ^ k) :
    r = s ∧ A = B :=
  recover_small ha hb (order_zero.mpr hA) (order_zero.mpr hB) hs

end Ternary.Bidirectional
end
end
