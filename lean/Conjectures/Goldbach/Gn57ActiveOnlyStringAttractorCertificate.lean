import Mathlib


theorem Conjectures.Goldbach.Gn57ActiveOnlyStringAttractorCertificate : (∀ (m n : ℕ), (m + n = 14104 ∧ n < 7140 ∧ Nat.Prime n ∧ n % 41 = 10 ∧ Nat.Prime m ∧ n % 13 = 5 ∧ n - m = 102 ∧ 6980 < m ∧ m < n ∧ m % 29 = 12) → n < 7140 ∧ m < n ∧ n % 41 = 10 ∧ Nat.Prime m ∧ m + n = 14104 ∧ n % 13 = 5 ∧ Nat.Prime n ∧ m % 29 = 12 ∧ n - m = 102 ∧ 6980 < m) := by
  classical
  intro m n h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (assumption; done)
    | (positivity; done)
    | (omega; done)
    | (linarith; done)
    | (nlinarith; done)
    | (norm_num; done)
    | (simp_all; done)
    | (field_simp; first | (assumption; done) | (positivity; done) | (omega; done) | (norm_num; done) | (linarith; done) | (nlinarith; done))
