import Mathlib

theorem Conjectures.Goldbach.PiJointProjection : (by
  classical
  exact
    ∀ (X : Finset ℕ) (f g k h : ℕ → ℝ),
    let br := fun a b : ℕ → ℝ => ∑ x ∈ X, a x * b x
    let y := fun x => 3 * g x - 2 * k x
    let D := br h h
    0 < D →
    (br f h * br y h - D * (3 * br f g - 2 * br f k)) ^ 2 ≤
    (D * br f f - (br f h)^2) * (D * br y y - (br y h)^2)) := by
  intro X f g k h br y D hD
  let p := fun (a : ℕ → ℝ) x => D * a x - br a h * h x
  have eq (a b : ℕ → ℝ) : br (p a) (p b) = D * (D * br a b - br a h * br b h) := by
    calc
      _ = D^2 * br a b - (D * br b h) * br a h - (D * br a h) * br b h +
          (br a h * br b h) * br h h := by
        simp only [br,p,Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intros
        simp only [← Finset.mul_sum]
        ring
      _ = _ := by unfold D; ring
  have hy : br f y = 3 * br f g - 2 * br f k := by
    dsimp [br,y]
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intros
    ring
  have hs := Finset.sum_mul_sq_le_sq_mul_sq X (p f) (p y)
  simp only [sq] at hs
  change br (p f) (p y) * br (p f) (p y) ≤ br (p f) (p f) * br (p y) (p y) at hs
  rw [eq,eq,eq,hy] at hs
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hD)
  linarith only [hs]
