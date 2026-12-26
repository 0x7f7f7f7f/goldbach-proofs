import Mathlib
import Conjectures.Goldbach.LiLiuRampFloor.Small
import Conjectures.Goldbach.LiLiuRampFloor.Middle
import Conjectures.Goldbach.LiLiuRampFloor.Large

/-!
The short Möbius ramp on the central third.

* Reflection exchanges the two finite sums, including both endpoints.
* Small and Middle prove the finite bound with interval certificates.
  The sieve tables, residue minima and signed inequalities are checked
  by the kernel.
* Large bounds every larger scale using primitive character projections,
  compact windows, their differences and a local second moment estimate.
  The overlap uses 1440 cubed, which is less than three billion.
-/

theorem Conjectures.Goldbach.LiLiuRampFloor : (by
  classical
  exact ∀ X : ℕ, 128 ≤ X → Even X →
    let W : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ) *
      (Real.log X / 3 - Real.log d)
    let H := fun n : ℕ => ∑ d ∈ n.divisors.filter (fun d => d ^ 3 ≤ X), W d
    (1 / 3 : ℝ) * X ≤ ∑ p ∈ (Finset.Icc ((X + 2) / 3) (2 * X / 3)).filter Nat.Prime, Real.log p * H (X - p)) := by
  intro X hX he
  change (1 / 3 : ℝ) * X ≤ CentralRamp.total X (CentralRamp.short X)
  rcases le_total X 100000000 with hi | lo
  · exact CentralRamp.Kernel2.floorThrough100000000 hX hi he
  rcases le_total X 3000000000 with hi | h
  · exact CentralRamp.Tile.Calc.Production.floor X lo hi he
  exact CentralRamp.Explicit.floor_above_1440_cube (by omega) he
