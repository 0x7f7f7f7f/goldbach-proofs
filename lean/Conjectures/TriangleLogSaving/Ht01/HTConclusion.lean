import Mathlib
import Conjectures.TriangleLogSaving.Ht01.HTGeometry
import Conjectures.TriangleLogSaving.Ht01.HTSeven
import Conjectures.TriangleLogSaving.Ht01.HTJoin
import Conjectures.TriangleLogSaving.Ht01.HTPairEnd

namespace HT01

/-- The lift even gives equality of counts in every class modulo the
quarter period, at every large dimension other than powers of two. -/
theorem trial_of_not_power {d : ℕ} (hd : 11 ≤ d) (hn : ∀ k : ℕ, d ≠ 2^k) : Trial d := by
  let p := d-4
  have hp : 7 ≤ p := by omega
  have he : p+4 = d := by omega
  obtain ⟨B, S₀, S₁, h⟩ := Lift.pairing_of_not_power
    (Lift.restricted_pairing Lift.seven) hp (by rw [he]; exact hn)
  rw [← he]
  exact trial_of_pairing hp h

end HT01
