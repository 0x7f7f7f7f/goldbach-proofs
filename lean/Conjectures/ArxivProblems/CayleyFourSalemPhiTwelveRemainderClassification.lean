import Mathlib

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiTwelveRemainderClassification : ∀ A B C D : ℤ, (D - B) ^ 2 + (C - A) ^ 2 = 1 → ((A - B + D) ^ 2 - (A - B + D) * (C - B) + (C - B) ^ 2 = 1 ∨ (A - B + D) ^ 2 - (A - B + D) * (C - B) + (C - B) ^ 2 = 4 ∨ (A - B + D) ^ 2 - (A - B + D) * (C - B) + (C - B) ^ 2 = 25) → ((D - A - B) ^ 2 + (D - A - B) * (B + C) + (B + C) ^ 2 = 1 ∨ (D - A - B) ^ 2 + (D - A - B) * (B + C) + (B + C) ^ 2 = 4 ∨ (D - A - B) ^ 2 + (D - A - B) * (B + C) + (B + C) ^ 2 = 25) → (A = (-2) ∧ B = (-1) ∧ C = (-1) ∧ D = (-1)) ∨ (A = (-2) ∧ B = 1 ∧ C = (-1) ∧ D = 1) ∨ (A = (-1) ∧ B = (-1) ∧ C = (-1) ∧ D = (-2)) ∨ (A = (-1) ∧ B = 0 ∧ C = 0 ∧ D = 0) ∨ (A = (-1) ∧ B = 1 ∧ C = (-1) ∧ D = 2) ∨ (A = 0 ∧ B = (-1) ∧ C = 0 ∧ D = 0) ∨ (A = 0 ∧ B = 0 ∧ C = 1 ∧ D = 0) ∨ (A = 0 ∧ B = 0 ∧ C = (-1) ∧ D = 0) ∨ (A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 1) ∨ (A = 0 ∧ B = 0 ∧ C = 0 ∧ D = (-1)) ∨ (A = 0 ∧ B = 1 ∧ C = 0 ∧ D = 0) ∨ (A = 1 ∧ B = (-1) ∧ C = 1 ∧ D = (-2)) ∨ (A = 1 ∧ B = 0 ∧ C = 0 ∧ D = 0) ∨ (A = 1 ∧ B = 1 ∧ C = 1 ∧ D = 2) ∨ (A = 2 ∧ B = (-1) ∧ C = 1 ∧ D = (-1)) ∨ (A = 2 ∧ B = 1 ∧ C = 1 ∧ D = 1) := by
  intro A B C D h4 h3 h6
  obtain ⟨p, hp⟩ : ∃ p : ℤ, C = A + p := ⟨C - A, by ring⟩
  obtain ⟨q, hq⟩ : ∃ q : ℤ, D = B + q := ⟨D - B, by ring⟩
  subst hp
  subst hq
  have h3le : (A - B + (B + q)) ^ 2 - (A - B + (B + q)) * (A + p - B) + (A + p - B) ^ 2 ≤ 25 := by
    rcases h3 with h | h | h <;> omega
  have h6le : (B + q - A - B) ^ 2 + (B + q - A - B) * (B + (A + p)) + (B + (A + p)) ^ 2 ≤ 25 := by
    rcases h6 with h | h | h <;> omega
  have hp1 : -1 ≤ p := by
    nlinarith [sq_nonneg (p + 1), sq_nonneg q, h4]
  have hp2 : p ≤ 1 := by
    nlinarith [sq_nonneg (p - 1), sq_nonneg q, h4]
  have hq1 : -1 ≤ q := by
    nlinarith [sq_nonneg (q + 1), sq_nonneg p, h4]
  have hq2 : q ≤ 1 := by
    nlinarith [sq_nonneg (q - 1), sq_nonneg p, h4]
  have hA2 : A ^ 2 ≤ 34 := by
    nlinarith [sq_nonneg (2 * (A + p - B) - (A + q)), sq_nonneg (2 * (B + (A + p)) + (q - A)),
      sq_nonneg q, h3le, h6le]
  have hB2 : B ^ 2 ≤ 34 := by
    nlinarith [sq_nonneg (2 * (A + q) - (A + p - B)), sq_nonneg (2 * (q - A) + (B + (A + p))),
      sq_nonneg (A + p), h3le, h6le]
  have hA1 : -5 ≤ A := by
    by_contra h
    push_neg at h
    nlinarith [sq_nonneg (A + 6), h, hA2]
  have hA2' : A ≤ 5 := by
    by_contra h
    push_neg at h
    nlinarith [sq_nonneg (A - 6), h, hA2]
  have hB1 : -5 ≤ B := by
    by_contra h
    push_neg at h
    nlinarith [sq_nonneg (B + 6), h, hB2]
  have hB2' : B ≤ 5 := by
    by_contra h
    push_neg at h
    nlinarith [sq_nonneg (B - 6), h, hB2]
  interval_cases p <;> interval_cases q <;> norm_num at h4 <;> interval_cases A <;>
    interval_cases B <;> norm_num at h3 <;> norm_num at h6 <;> decide
