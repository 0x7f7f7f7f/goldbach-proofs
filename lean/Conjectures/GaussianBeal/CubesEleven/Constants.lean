import Conjectures.Erdos.Oai14Beal.CyclicPart01

namespace CubesEleven

open Real OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Fiber

-- Scale the two score terms together relative to the verified M = 3 estimate.
private theorem scale_score (b : Bool) :
    1.05626 * (six.unitGain 3 b + 16 / 23) ≤ six.unitGain 11 b + 16 / 23 := by
  have hs : (1.05626 : ℝ) * √(8 / 9) ≤ √(120 / 121) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8 / 9)]
    norm_num
  have h := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ exp (-six.s.weightLog b / 2) * √(31 / 8) by positivity)
  simp only [unitGain, Shape.score, Fiber.q]
  rw [show ((3:ℝ)-1)/3*(2*1-(3-1)/3) = 8/9 by norm_num,
      show ((11:ℝ)-1)/11*(2*1-(11-1)/11) = 120/121 by norm_num]
  linear_combination (16 / 23) * h

theorem valid : six.Valid 11 0.4619 := by
  refine ⟨by norm_num [minM], by norm_num [cap], ?_⟩
  linarith only [valid_six.tame, scale_score true, scale_score six.same]

private theorem scale_nine (b : Bool) :
    1.05409 * (six.unitGain 3 b + 16 / 23) ≤ six.unitGain 9 b + 16 / 23 := by
  have hs : (1.05409 : ℝ) * √(8 / 9) ≤ √(80 / 81) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8 / 9)]
    norm_num
  have h := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ exp (-six.s.weightLog b / 2) * √(31 / 8) by positivity)
  simp only [unitGain, Shape.score, Fiber.q]
  rw [show ((3:ℝ)-1)/3*(2*1-(3-1)/3) = 8/9 by norm_num,
      show ((9:ℝ)-1)/9*(2*1-(9-1)/9) = 80/81 by norm_num]
  linear_combination (16 / 23) * h

theorem nine : six.Valid 9 0.459 := by
  refine ⟨by norm_num [minM], by norm_num [cap], ?_⟩
  linarith only [valid_six.tame, scale_nine true, scale_nine six.same]

theorem expense : six.expense 2 ≤ 3.696 := by
  have h := expense_six
  simp only [Fiber.expense, Nat.cast_one, mul_one] at h
  have hl : log 2 ≤ 0.694 := by
    linarith only [Real.log_two_lt_d9]
  have hu : max 0 (log (six.d * 2) + budget six.q) ≤
      max 0 (log six.d + budget six.q) + 0.694 := by
    rw [Real.log_mul six.d_pos.ne' (by norm_num)]
    refine max_le ?_ ?_
    · linarith only [le_max_left (0 : ℝ) (log six.d + budget six.q)]
    · linarith only [hl, le_max_right (0 : ℝ) (log six.d + budget six.q)]
  simp only [Fiber.expense, Nat.cast_ofNat]
  linarith only [h, hu]

end CubesEleven
