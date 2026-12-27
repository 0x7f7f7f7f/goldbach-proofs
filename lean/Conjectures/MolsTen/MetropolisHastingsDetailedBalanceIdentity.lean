import Mathlib

theorem Conjectures.MolsTen.MetropolisHastingsDetailedBalanceIdentity : ∀ (πx πy qxy qyx : ℝ), 0 < πx → 0 < πy → 0 < qxy → 0 < qyx → πx * qxy * min 1 (πy * qyx / (πx * qxy)) = πy * qyx * min 1 (πx * qxy / (πy * qyx)) ∧ 0 ≤ min 1 (πy * qyx / (πx * qxy)) ∧ min 1 (πy * qyx / (πx * qxy)) ≤ 1 ∧ πx * qxy * min 1 (πy * qyx / (πx * qxy)) ≤ πx * qxy ∧ πx * qxy * min 1 (πy * qyx / (πx * qxy)) ≤ πy * qyx := by
  intro πx πy qxy qyx hπx hπy hqxy hqyx
  set A := πx * qxy with hA
  set B := πy * qyx with hB
  have hApos : 0 < A := mul_pos hπx hqxy
  have hBpos : 0 < B := mul_pos hπy hqyx
  have hmain : A * min 1 (B / A) = B * min 1 (A / B) := by
    rcases le_total B A with h | h
    · have h1 : min 1 (B / A) = B / A :=
        min_eq_right (by rw [div_le_one hApos]; exact h)
      have h2 : min 1 (A / B) = 1 :=
        min_eq_left (by rw [le_div_iff₀ hBpos]; simp; linarith)
      rw [h1, h2]
      field_simp
    · have h1 : min 1 (B / A) = 1 :=
        min_eq_left (by rw [le_div_iff₀ hApos]; simp; linarith)
      have h2 : min 1 (A / B) = A / B :=
        min_eq_right (by rw [div_le_one hBpos]; exact h)
      rw [h1, h2]
      field_simp
  refine ⟨hmain, le_min (by norm_num) (by positivity), min_le_left _ _, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) (B / A)) hApos.le
    simpa using h
  · rw [hmain]
    have h := mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) (A / B)) hBpos.le
    simpa using h
