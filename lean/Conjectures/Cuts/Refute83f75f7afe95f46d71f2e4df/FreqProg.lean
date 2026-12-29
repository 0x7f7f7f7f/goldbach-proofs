import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.FreqWave

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace EG02

variable {P : ℕ} [Fact P.Prime]

namespace Freq

theorem prog_small (i : ZMod P) (hi : i ≠ 0) (b : ℕ) (hb : 0 < b)
    (t : ℤ) (ht : (t : ZMod P) = i) (ht' : |t| * (2*b) ≤ (P : ℤ)) : ‖prog i b‖ ≤ 2 := by
  have hp : (0 : ℝ) < P := by exact_mod_cast (Fact.out : Nat.Prime P).pos
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have ht0 : t ≠ 0 := by intro he; apply hi; rw [← ht, he, Int.cast_zero]
  have ht0' : (0 : ℝ) < |(t : ℝ)| := abs_pos.mpr (by exact_mod_cast ht0)
  have hl : 4 * ((b : ℝ) * |(t : ℝ)|) / P ≤ ‖wave i b - 1‖ := by
    have hs : |(b : ℤ)*t| * 2 ≤ (P : ℤ) := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg b)]
      nlinarith
    have he := chord_lower (P := P) ((b : ℤ)*t) hs
    simpa only [Int.cast_mul, Int.cast_natCast, ht, abs_mul, abs_of_pos hb', wave] using he
  have hpos : 0 < ‖wave i b - 1‖ := lt_of_lt_of_le (by positivity) hl
  let m := (P-1)/b
  let u : ℤ := ((m*b : ℕ) : ℤ) - P
  have hu : |u| ≤ (b : ℤ) := by
    have hp₀ := (Fact.out : Nat.Prime P).pos
    have hs : (P-1) % b + m*b = P-1 := Nat.mod_add_div' _ _
    have hr := Nat.mod_lt (P-1) hb
    unfold u
    rw [abs_le]
    omega
  have he : wave i b ^ m = ZMod.stdAddChar ((u*t : ℤ) : ZMod P) := by
    rw [wave, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← mul_assoc]
    unfold u
    rw [Int.cast_mul, ht, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self,
      sub_zero, Nat.cast_mul]
  apply (mul_le_mul_iff_of_pos_right hpos).mp
  rw [prog_geom, he]
  refine (chord_upper _).trans ?_
  rw [Int.cast_mul, abs_mul]
  have hu' : |(u : ℝ)| ≤ b := by exact_mod_cast hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ 2 by norm_num))
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hp]
  nlinarith [mul_le_mul_of_nonneg_right hu' ht0'.le]

theorem prog_as_sum (i : ZMod P) (b : ℕ) (hb : 0 < b) :
    (∑ x ∈ univ.filter (fun x : ZMod P => x.val ≠ 0 ∧ b ∣ x.val),
      ZMod.stdAddChar (x*i)) = prog i b := by
  have hr (t : ℕ) (ht : t ∈ range ((P-1)/b)) : (t+1)*b < P := by
    have hmul := (Nat.le_div_iff_mul_le hb).mp (Nat.succ_le_of_lt (mem_range.mp ht))
    have hp := (Fact.out : Nat.Prime P).pos
    rw [Nat.succ_eq_add_one] at hmul
    omega
  have hs (x : ZMod P) (hx : x.val ≠ 0 ∧ b ∣ x.val) :
      (x.val/b-1+1)*b = x.val ∧ x.val/b-1 < (P-1)/b := by
    have hp : 1 ≤ x.val/b := (Nat.le_div_iff_mul_le hb).mpr (by
      rw [one_mul]
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero hx.1) hx.2)
    have hh : x.val/b ≤ (P-1)/b := Nat.div_le_div_right (Nat.le_pred_of_lt x.val_lt)
    exact ⟨by rw [Nat.sub_add_cancel hp, Nat.div_mul_cancel hx.2], by omega⟩
  rw [prog, Finset.mul_sum]
  symm
  refine sum_nbij' (fun t : ℕ => (((t+1)*b : ℕ) : ZMod P)) (fun x => x.val/b-1)
    ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [mem_filter, ZMod.val_natCast_of_lt (hr _ ht)]
    exact ⟨mem_univ _, (Nat.mul_pos (by omega) hb).ne', dvd_mul_left _ _⟩
  · intro x hx
    exact mem_range.mpr (hs x (mem_filter.mp hx).2).2
  · intro t ht
    rw [ZMod.val_natCast_of_lt (hr _ ht), Nat.mul_div_cancel _ hb, Nat.add_sub_cancel]
  · intro x hx
    rw [(hs x (mem_filter.mp hx).2).1, ZMod.natCast_zmod_val]
  · intro t _
    rw [wave, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    push_cast
    ring

theorem center_zero (f : ZMod P → ℝ) :
    coeff (fun x => f x - (𝔼 y, f y)) 0 = 0 := by
  simp only [coeff, mul_zero, neg_zero, AddChar.map_zero_eq_one, mul_one, Complex.ofReal_sub]
  rw [expect_sub_distrib, Fintype.expect_const, ofReal_avg, sub_self]

theorem center_as_sum (D : Finset ℕ) (hd : ∀ b ∈ D, 0 < b) (i : ZMod P) (hi : i ≠ 0) :
    coeff (fun x : ZMod P => mults D x - (𝔼 y : ZMod P, mults D y)) i =
      (∑ b ∈ D, prog (-i) b) / (P : ℂ) := by
  have hs : (𝔼 x : ZMod P, ZMod.stdAddChar (-(x*i))) = 0 := by
    simp_rw [show ∀ x : ZMod P, -(x*i) = (-i)*x from fun x => by ring]
    rw [avg_wave, ite_eq_right (neg_ne_zero.mpr hi)]
  simp only [coeff, Complex.ofReal_sub, sub_mul]
  rw [expect_sub_distrib, ← mul_expect, hs, mul_zero, sub_zero, Fintype.expect_eq_sum_div_card,
    ZMod.card]
  simp only [mults, Complex.ofReal_sum, Finset.sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun b hb => ?_
  rw [← prog_as_sum _ _ (hd b hb), sum_filter]
  refine sum_congr rfl fun x _ => ?_
  simp [apply_ite Complex.ofReal, ite_mul]

end Freq

end EG02
