import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.Sizes
open Finset
noncomputable section
namespace FWL.Good

variable {n : ℕ} (h : Good n)
include h

theorem floor_pos {z : ℝ} (hz : 0 ≤ z) : 0 < ⌊(n : ℝ) ^ z⌋₊ :=
  Nat.floor_pos.mpr (Real.one_le_rpow h.real_one hz)

theorem floor_half {z : ℝ} (hz : 0 ≤ z) :
    (n : ℝ) ^ z ≤ 2 * (⌊(n : ℝ) ^ z⌋₊ : ℝ) := by
  have ha : (1 : ℝ) ≤ ⌊(n : ℝ) ^ z⌋₊ := by exact_mod_cast h.floor_pos hz
  linarith only [ha, Nat.lt_floor_add_one ((n : ℝ) ^ z)]

theorem upos : 0 < U n := h.floor_pos (by norm_num)
theorem bpos : 0 < B n := h.floor_pos (by norm_num)
theorem qpos : 0 < Q n := h.floor_pos (by norm_num)
theorem jpos : 0 < J n := h.floor_pos (by norm_num)

theorem u_b : U n ≤ B n := Nat.floor_mono <|
  Real.rpow_le_rpow_of_exponent_le h.real_one (by norm_num : (1/16:ℝ) ≤ 1/4)
theorem j_b : J n ≤ B n := Nat.floor_mono <|
  Real.rpow_le_rpow_of_exponent_le h.real_one (by norm_num : (1/5:ℝ) ≤ 1/4)
theorem b_q : B n ≤ Q n := Nat.floor_mono <|
  Real.rpow_le_rpow_of_exponent_le h.real_one (by norm_num : (1/4:ℝ) ≤ 1/3)
theorem q_n : Q n ≤ n := by
  have h1 : (Q n : ℝ) ≤ n := (Nat.floor_le (by positivity : (0:ℝ) ≤ (n:ℝ)^(1/3:ℝ))).trans <|
    (Real.rpow_le_rpow_of_exponent_le h.real_one (by norm_num : (1/3:ℝ) ≤ 1)).trans <|
    (Real.rpow_one _).le
  exact_mod_cast h1

theorem l_m : L n ^ 100 ≤ M n := by
  unfold L M
  rw [← Real.rpow_mul_natCast (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le h.real_one (by norm_num)

theorem q_cube : (Q n : ℝ)^3 ≤ n := by
  refine (pow_le_pow_left₀ (by positivity)
    (Nat.floor_le (by positivity : (0:ℝ) ≤ (n:ℝ)^(1/3:ℝ))) 3).trans ?_
  rw [← Real.rpow_mul_natCast h.real_pos.le, show (1 / 3 : ℝ) * ↑(3 : ℕ) = 1 by norm_num,
    Real.rpow_one]

theorem b_u : (B n : ℝ) * (U n : ℝ)^2 ≤ n := by
  have hb : (B n : ℝ) ≤ (n:ℝ)^(1/4:ℝ) := Nat.floor_le (by positivity)
  have hu : (U n : ℝ) ≤ (n:ℝ)^(1/16:ℝ) := Nat.floor_le (by positivity)
  refine (mul_le_mul hb (pow_le_pow_left₀ (by positivity) hu 2) (by positivity) (by positivity)).trans ?_
  rw [← Real.rpow_mul_natCast h.real_pos.le, ← Real.rpow_add h.real_pos]
  exact (Real.rpow_le_rpow_of_exponent_le h.real_one (by norm_num : (1/4:ℝ)+(1/16:ℝ)*↑(2:ℕ)≤1)).trans
    (Real.rpow_one _).le

theorem u_q : (U n : ℝ) * (Q n : ℝ)^2 * M n ≤ n := by
  have hu : (U n : ℝ) ≤ (n:ℝ)^(1/16:ℝ) := Nat.floor_le (by positivity)
  have hq : (Q n : ℝ) ≤ (n:ℝ)^(1/3:ℝ) := Nat.floor_le (by positivity)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul hu (pow_le_pow_left₀ (by positivity) hq 2) (by positivity) (by positivity)) h.m_pos.le).trans ?_
  unfold M
  rw [← Real.rpow_mul_natCast h.real_pos.le, ← Real.rpow_add h.real_pos, ← Real.rpow_add h.real_pos]
  exact (Real.rpow_le_rpow_of_exponent_le h.real_one
    (by norm_num : (1/16:ℝ)+(1/3:ℝ)*↑(2:ℕ)+(1/128:ℝ)≤1)).trans (Real.rpow_one _).le

theorem j_m : (J n : ℝ) * M n ≤ B n := by
  have hn := h.real_pos
  have hj : (J n : ℝ) ≤ (n:ℝ)^(1/5:ℝ) := Nat.floor_le (by positivity)
  have h2 : 2 ≤ L n := by linarith only [h.big]
  have ha := (mul_le_mul h2 (mul_le_mul_of_nonneg_right hj h.m_pos.le)
    (mul_nonneg (Nat.cast_nonneg _) h.m_pos.le) h.nonneg)
  refine le_of_mul_le_mul_left (ha.trans ?_) (by norm_num : (0:ℝ)<2)
  unfold L M
  rw [← Real.rpow_add hn, ← Real.rpow_add hn]
  exact (Real.rpow_le_rpow_of_exponent_le h.real_one
    (by norm_num : (1/100000:ℝ)+(1/5+1/128)≤1/4)).trans (h.floor_half (by norm_num))

theorem mq_jb : M n ^ 2 * (Q n : ℝ) ≤ (J n : ℝ) * B n := by
  have hq : (Q n : ℝ) ≤ (n:ℝ)^(1/3:ℝ) := Nat.floor_le (by positivity)
  have h4 : 4 ≤ L n := by linarith only [h.big]
  have ha := (mul_le_mul h4 (mul_le_mul_of_nonneg_left hq (sq_nonneg (M n)))
    (by positivity) h.nonneg)
  refine le_of_mul_le_mul_left (ha.trans ?_) (by norm_num : (0:ℝ)<4)
  unfold L M
  rw [← Real.rpow_mul_natCast h.real_pos.le, ← Real.rpow_add h.real_pos, ← Real.rpow_add h.real_pos]
  have hp := Real.rpow_le_rpow_of_exponent_le h.real_one
    (by norm_num : (1/100000:ℝ)+((1/128)*↑(2:ℕ)+1/3)≤1/5+1/4)
  refine hp.trans ?_
  rw [Real.rpow_add h.real_pos]
  refine (mul_le_mul (h.floor_half (by norm_num : (0:ℝ)≤1/5))
    (h.floor_half (by norm_num : (0:ℝ)≤1/4)) (by positivity) (by positivity)).trans ?_
  unfold J B; exact le_of_eq (by ring)

end FWL.Good
