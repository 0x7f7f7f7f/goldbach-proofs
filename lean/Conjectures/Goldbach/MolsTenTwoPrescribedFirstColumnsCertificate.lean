import Mathlib

theorem Conjectures.Goldbach.MolsTenTwoPrescribedFirstColumnsCertificate : (∀ (a b : ℕ), (11890 = a + b ∧ 5870 < a ∧ Nat.Prime a ∧ a % 29 = 16 ∧ b < 6020 ∧ Nat.Prime b ∧ b % 41 = 1 ∧ b - a = 84) → (b - a = 84 ∧ b % 41 = 1 ∧ b < 6020) ∧ (Nat.Prime a ∧ a % 29 = 16) ∧ (Nat.Prime b ∧ 5870 < a ∧ 11890 = a + b)) := by
  classical
  intros
  repeat' apply And.intro
  all_goals first
    | solve | assumption
    | solve | omega
    | solve | rfl
    | solve | positivity
    | solve | ring
    | solve | linarith
    | solve | simp_all
    | solve | grind
    | solve | aesop
