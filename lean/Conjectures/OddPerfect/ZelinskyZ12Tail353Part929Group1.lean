import Mathlib
import Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Group1.Intervals

theorem Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Group1 : (∀ y u v : ℕ, ((90868107 ≤ y ∧ y < 92468107)) → y < u → u < v → y.Prime → u.Prime → v.Prime →
 Nat.gcd 83623935 (y-1) ∣ 3 → 83623935*y*u*v ≠ 83623936*(y-1)*(u-1)*(v-1)+3) := by
  intro y u v r hyu huv py pu pv hg
  rcases r with ⟨hl,hh⟩
  · exact Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Group1.Z12Summit.exclude Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Group1.case0 hl hh (by omega) py pu pv hyu huv hg
