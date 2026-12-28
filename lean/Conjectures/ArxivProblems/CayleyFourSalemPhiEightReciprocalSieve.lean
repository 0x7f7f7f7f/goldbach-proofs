import Mathlib

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiEightReciprocalSieve : ∀ A B C D : ℤ, (D - B) ^ 2 + (C - A) ^ 2 = 1 → ((A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2) ^ 2 - 2 * (D * (C - A) + B * (A + C)) ^ 2 = 1 ∨ (A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2) ^ 2 - 2 * (D * (C - A) + B * (A + C)) ^ 2 = 4 ∨ (A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2) ^ 2 - 2 * (D * (C - A) + B * (A + C)) ^ 2 = 25) → ((B = 0 ∧ C = (-A)) ∨ (A = 0 ∧ D = B) ∨ (D = 0 ∧ C = A) ∨ (C = 0 ∧ D = (-B))) → ((B = 0 ∧ C = (-A)) ∧ ((A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 1) ∨ (A = 0 ∧ B = 0 ∧ C = 0 ∧ D = (-1)))) ∨ ((A = 0 ∧ D = B) ∧ ((A = 0 ∧ B = (-1) ∧ C = (-1) ∧ D = (-1)) ∨ (A = 0 ∧ B = (-1) ∧ C = 1 ∧ D = (-1)) ∨ (A = 0 ∧ B = 0 ∧ C = (-1) ∧ D = 0) ∨ (A = 0 ∧ B = 0 ∧ C = 1 ∧ D = 0) ∨ (A = 0 ∧ B = 1 ∧ C = (-1) ∧ D = 1) ∨ (A = 0 ∧ B = 1 ∧ C = 1 ∧ D = 1))) ∨ ((D = 0 ∧ C = A) ∧ ((A = (-1) ∧ B = (-1) ∧ C = (-1) ∧ D = 0) ∨ (A = (-1) ∧ B = 1 ∧ C = (-1) ∧ D = 0) ∨ (A = 0 ∧ B = (-1) ∧ C = 0 ∧ D = 0) ∨ (A = 0 ∧ B = 1 ∧ C = 0 ∧ D = 0) ∨ (A = 1 ∧ B = (-1) ∧ C = 1 ∧ D = 0) ∨ (A = 1 ∧ B = 1 ∧ C = 1 ∧ D = 0))) ∨ ((C = 0 ∧ D = (-B)) ∧ ((A = 1 ∧ B = 0 ∧ C = 0 ∧ D = 0) ∨ (A = (-1) ∧ B = 0 ∧ C = 0 ∧ D = 0))) := by
  intro A B C D h4 h8 hrec
  have h8le : (A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2) ^ 2 - 2 * (D * (C - A) + B * (A + C)) ^ 2 ≤ 25 := by
    rcases h8 with h | h | h <;> omega
  rcases hrec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hA1 : -1 ≤ A := by nlinarith [sq_nonneg (A + 1), sq_nonneg D, h4]
    have hA2 : A ≤ 1 := by nlinarith [sq_nonneg (A - 1), sq_nonneg D, h4]
    have hD1 : -1 ≤ D := by nlinarith [sq_nonneg (D + 1), sq_nonneg A, h4]
    have hD2 : D ≤ 1 := by nlinarith [sq_nonneg (D - 1), sq_nonneg A, h4]
    interval_cases A <;> interval_cases D <;> norm_num at h4 <;> norm_num
  · have hC1 : -1 ≤ C := by nlinarith [sq_nonneg (C + 1), h4]
    have hC2 : C ≤ 1 := by nlinarith [sq_nonneg (C - 1), h4]
    interval_cases C <;> norm_num at h4
    · have hD1 : -1 ≤ D := by
        by_contra h
        push_neg at h
        nlinarith [sq_nonneg (D ^ 2 - 2), mul_pos (show (0 : ℤ) < D ^ 2 - 3 by nlinarith [sq_nonneg (D + 2), h]) (show (0 : ℤ) < D ^ 2 + 2 by positivity), h8le]
      have hD2 : D ≤ 1 := by
        by_contra h
        push_neg at h
        nlinarith [sq_nonneg (D ^ 2 - 2), mul_pos (show (0 : ℤ) < D ^ 2 - 3 by nlinarith [sq_nonneg (D - 2), h]) (show (0 : ℤ) < D ^ 2 + 2 by positivity), h8le]
      interval_cases D <;> norm_num
    · have hD1 : -1 ≤ D := by
        by_contra h
        push_neg at h
        nlinarith [sq_nonneg (D ^ 2 - 2), mul_pos (show (0 : ℤ) < D ^ 2 - 3 by nlinarith [sq_nonneg (D + 2), h]) (show (0 : ℤ) < D ^ 2 + 2 by positivity), h8le]
      have hD2 : D ≤ 1 := by
        by_contra h
        push_neg at h
        nlinarith [sq_nonneg (D ^ 2 - 2), mul_pos (show (0 : ℤ) < D ^ 2 - 3 by nlinarith [sq_nonneg (D - 2), h]) (show (0 : ℤ) < D ^ 2 + 2 by positivity), h8le]
      interval_cases D <;> norm_num
  · have hB1 : -1 ≤ B := by nlinarith [sq_nonneg (B + 1), h4]
    have hB2 : B ≤ 1 := by nlinarith [sq_nonneg (B - 1), h4]
    interval_cases B <;> norm_num at h4
    · have hC1 : -1 ≤ C := by
        by_contra h
        push_neg at h
        nlinarith [sq_nonneg (C ^ 2 - 2), mul_pos (show (0 : ℤ) < C ^ 2 - 3 by nlinarith [sq_nonneg (C + 2), h]) (show (0 : ℤ) < C ^ 2 + 2 by positivity), h8le]
      have hC2 : C ≤ 1 := by
        by_contra h
        push_neg at h
        nlinarith [sq_nonneg (C ^ 2 - 2), mul_pos (show (0 : ℤ) < C ^ 2 - 3 by nlinarith [sq_nonneg (C - 2), h]) (show (0 : ℤ) < C ^ 2 + 2 by positivity), h8le]
      interval_cases C <;> norm_num
    · have hC1 : -1 ≤ C := by
        by_contra h
        push_neg at h
        nlinarith [sq_nonneg (C ^ 2 - 2), mul_pos (show (0 : ℤ) < C ^ 2 - 3 by nlinarith [sq_nonneg (C + 2), h]) (show (0 : ℤ) < C ^ 2 + 2 by positivity), h8le]
      have hC2 : C ≤ 1 := by
        by_contra h
        push_neg at h
        nlinarith [sq_nonneg (C ^ 2 - 2), mul_pos (show (0 : ℤ) < C ^ 2 - 3 by nlinarith [sq_nonneg (C - 2), h]) (show (0 : ℤ) < C ^ 2 + 2 by positivity), h8le]
      interval_cases C <;> norm_num
  · have hA1 : -1 ≤ A := by nlinarith [sq_nonneg (A + 1), sq_nonneg B, h4]
    have hA2 : A ≤ 1 := by nlinarith [sq_nonneg (A - 1), sq_nonneg B, h4]
    have hB1 : -1 ≤ B := by nlinarith [sq_nonneg (B + 1), sq_nonneg A, h4]
    have hB2 : B ≤ 1 := by nlinarith [sq_nonneg (B - 1), sq_nonneg A, h4]
    interval_cases A <;> interval_cases B <;> norm_num at h4 <;> norm_num
