import Conjectures.Erdos.Oai14Beal.CyclicPart01

namespace CubesLarge

open Real OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Fiber

-- Scale the two score terms together relative to the verified M = 3 estimate.
private theorem scale_score (b : Bool) :
    1.05233 * (six.unitGain 3 b + 16 / 23) ≤ six.unitGain 8 b + 16 / 23 := by
  have hs : (1.05233 : ℝ) * √(8 / 9) ≤ √(63 / 64) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8 / 9)]
    norm_num
  have h := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ exp (-six.s.weightLog b / 2) * √(31 / 8) by positivity)
  simp only [unitGain, Shape.score, Fiber.q]
  rw [show ((3:ℝ)-1)/3*(2*1-(3-1)/3) = 8/9 by norm_num,
      show ((8:ℝ)-1)/8*(2*1-(8-1)/8) = 63/64 by norm_num]
  linear_combination (16 / 23) * h

theorem valid : six.Valid 8 0.4576 := by
  refine ⟨by norm_num [minM], by norm_num [cap], ?_⟩
  linarith only [valid_six.tame, scale_score true, scale_score six.same]

theorem expense : six.expense 4 ≤ 4.39 := by
  have h := expense_six
  simp only [Fiber.expense, Nat.cast_one, mul_one] at h
  have hl : log 4 ≤ 1.387 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  have hu : max 0 (log (six.d * 4) + budget six.q) ≤
      max 0 (log six.d + budget six.q) + 1.387 := by
    rw [Real.log_mul six.d_pos.ne' (by norm_num)]
    refine max_le ?_ ?_
    · linarith only [le_max_left (0 : ℝ) (log six.d + budget six.q)]
    · linarith only [hl, le_max_right (0 : ℝ) (log six.d + budget six.q)]
  simp only [Fiber.expense, Nat.cast_ofNat]
  linarith only [h, hu]

end CubesLarge
