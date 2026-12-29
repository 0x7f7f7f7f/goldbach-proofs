import Conjectures.TriangleLogSaving.Ek01.Base
import Mathlib.Data.Nat.Factorial.Basic

/-! A single modulus records all small congruence conditions. -/

namespace EK01

def Q : ℕ := Nat.factorial 105

theorem Qdiv {m : ℕ} (hm : 0 < m) (h : m ≤ 105) : m ∣ Q :=
  Nat.dvd_factorial hm h

theorem Qlarge : 105 ≤ Q := Nat.self_le_factorial 105

end EK01
