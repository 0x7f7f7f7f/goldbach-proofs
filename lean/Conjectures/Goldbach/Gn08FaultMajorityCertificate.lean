import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Ring.Parity

theorem Conjectures.Goldbach.Gn08FaultMajorityCertificate : (
∀ (a b c d : ℕ), a < b → b < c → c < d → Nat.Prime a → Nat.Prime d → a + d = 238 → b + c = 244 → d - a = 36 → Odd b → a < b ∧ b < c ∧ c < d ∧ Nat.Prime a ∧ Nat.Prime d ∧ a + d = 238 ∧ b + c = 244 ∧ d - a = 36 ∧ Odd b
) := by
  intro _ _ _ _ p0 p1 p2 p3 p4 p5 p6 p7 p8
  exact ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩
