import Mathlib
import Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Tiles0Part206.Sound
import Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Tiles618Part824.Interval

theorem Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Tiles618Part824 : (∀ y u v : ℕ, 146032161 ≤ y → y ≤ 152782368 → y < u → u < v → y.Prime → u.Prime →
 Nat.gcd 83623935 (y-1) ∣ 3 → 15750023506300963959372662311918770804551 ≤ 83623935*y*u*v →
 83623935*y*u*v ≠ 83623936*(y-1)*(u-1)*(v-1)+3) := by
  intro y u v hl hh hyu huv py pu hg hR
  exact Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Tiles0Part206.Z12Summit.exclude (by omega) (by omega) hyu huv py pu hg hR
    (by omega) (by omega) Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Tiles618Part824.covered
