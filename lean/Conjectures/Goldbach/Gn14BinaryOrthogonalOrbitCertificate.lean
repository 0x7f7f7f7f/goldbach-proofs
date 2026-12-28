import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Ring.Parity

theorem Conjectures.Goldbach.Gn14BinaryOrthogonalOrbitCertificate : (
∀ (a b c : ℕ), a < b → b < c → b - a = 14 → c - b = 14 → Nat.Prime a → Nat.Prime c → Odd b → a + b + c = 279 → a % 8 = 7 → a < b ∧ b < c ∧ b - a = 14 ∧ c - b = 14 ∧ Nat.Prime a ∧ Nat.Prime c ∧ Odd b ∧ a + b + c = 279 ∧ a % 8 = 7
) := by
  intro _ _ _ p0 p1 p2 p3 p4 p5 p6 p7 p8
  exact ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩
