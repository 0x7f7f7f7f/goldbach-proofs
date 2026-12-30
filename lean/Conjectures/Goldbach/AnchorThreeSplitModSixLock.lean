import Mathlib
open Finset
set_option maxHeartbeats 1600000 in

theorem Conjectures.Goldbach.AnchorThreeSplitModSixLock : (by
  classical
  exact ∀ p q r : ℕ, Nat.Prime p → Nat.Prime q → Nat.Prime r →
    3 < p → 3 < q → 3 < r → q + r = p + 3 →
    ((p % 6 = 1 → q % 6 = 5 ∧ r % 6 = 5) ∧
      (p % 6 = 5 → q % 6 = 1 ∧ r % 6 = 1) ∧
      q % 3 = r % 3 ∧ ¬ 3 ∣ p + 3)) := by
  intro p q r hp hq hr a b c e
  have ok (n : ℕ) (hn : Nat.Prime n) (h : 3 < n) : n % 6 = 1 ∨ n % 6 = 5 := by
    have t : ¬ 2 ∣ n := fun d => by have := (Nat.dvd_prime hn).mp d; omega
    have u : ¬ 3 ∣ n := fun d => by have := (Nat.dvd_prime hn).mp d; omega
    omega
  have x := ok p hp a
  have y := ok q hq b
  have z := ok r hr c
  omega
