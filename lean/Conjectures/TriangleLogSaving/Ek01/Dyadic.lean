import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring

namespace EK01

/-- A discrete bound on the increment of a positive integer power. -/
private theorem power_step (Y m : ℕ) :
    (Y+1)^m * Y ≤ Y^m * Y + m*(Y+1)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he := Nat.pow_le_pow_left (Nat.le_succ Y) (m+1)
    calc
      _ = ((Y+1)^m * Y)*(Y+1) := by rw [pow_succ]; ring
      _ ≤ (Y^m * Y + m*(Y+1)^m)*(Y+1) := Nat.mul_le_mul_right _ ih
      _ = Y^(m+1) * Y + m*(Y+1)^(m+1) + Y^(m+1) := by ring
      _ ≤ Y^(m+1) * Y + m*(Y+1)^(m+1) + (Y+1)^(m+1) := Nat.add_le_add_left he _
      _ = _ := by ring

private theorem scale_step (Z Y m : ℕ) (hY : 0 < Y) (hm : 14*m ≤ Y) :
    130*Z*(Y+1)^m ≤ 140*Z*Y^m := by
  have h : 13*(Y+1)^m ≤ 14*Y^m := by
    apply Nat.le_of_mul_le_mul_right _ hY
    have he := Nat.mul_le_mul_right ((Y+1)^m) hm
    rw [mul_assoc, mul_comm Y] at he
    rw [mul_assoc, mul_assoc 14]
    have hs := power_step Y m
    omega
  calc
    _ = 10*Z*(13*(Y+1)^m) := by ring
    _ ≤ 10*Z*(14*Y^m) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

private theorem scales_at_power (Z : ℕ) (hz : 0 < Z) (N m : ℕ) (hm : m ≠ 0) :
    ∃ T₀ : ℕ, 4 ≤ T₀ ∧ ∀ T ≥ T₀, ∃ Y : ℕ, N ≤ Y ∧
      125*Z*Y^m < T ∧ T ≤ 140*Z*Y^m := by
  let L := N+14*m+1
  refine ⟨130*Z*L^m+4,by omega,?_⟩
  intro T hT
  have hL : 130*Z*L^m ≤ T := by omega
  have ex : ∃ a : ℕ, T < 130*Z*a^m := by
    refine ⟨T+1,(Nat.lt_succ_self _).trans_le ?_⟩
    exact (Nat.le_self_pow hm _).trans
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hz))
  have ha : L < Nat.find ex := by
    apply (Nat.lt_find_iff ex L).mpr
    exact fun j hj => not_lt.mpr ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj m)).trans hL)
  let Y := Nat.find ex - 1
  have hy : L ≤ Y := by dsimp only [Y]; omega
  have hy' : Y+1 = Nat.find ex := by dsimp only [Y]; omega
  have he : 130*Z*Y^m ≤ T := not_lt.mp (Nat.find_min ex (show Y < Nat.find ex by omega))
  have hpos : 0 < Y := by dsimp only [L] at hy; omega
  refine ⟨Y,by dsimp only [L] at hy; omega,?_,?_⟩
  · exact (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by decide) hz)
      (Nat.pow_pos hpos)).trans_le he
  · refine le_trans ?_ (scale_step Z Y m hpos (by dsimp only [L] at hy; omega))
    rw [hy']
    exact (Nat.find_spec ex).le

theorem dyadic_scales (Z : ℕ) (hz : 0 < Z) (N : ℕ) :
    ∃ T₀ : ℕ, 4 ≤ T₀ ∧ ∀ T ≥ T₀, ∃ Y : ℕ, N ≤ Y ∧
      125*Z*Y^2000 < T ∧ T ≤ 140*Z*Y^2000 :=
  scales_at_power Z hz N 2000 (by decide)

end EK01
