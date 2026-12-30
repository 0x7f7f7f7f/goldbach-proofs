import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.ThinBound

theorem Conjectures.SunTwentyFour.TargetExceptionalSetHalf : (by
  classical
  exact
    let A : ℕ → Prop := fun n =>
      ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ z ≤ w ∧ IsSquare x ∧ IsSquare (x + 24 * y)
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter (fun n => ¬ A n)).card : ℝ) ≤
        C * (X : ℝ) ^ ((1 : ℝ) / 2 + ε)) := by
  exact HalfSun.global_bound HalfSun.thin
