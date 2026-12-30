import Mathlib

theorem Conjectures.LanglandsBridges.DanusPositiveSeriesBoundary : (by
  classical
  exact
    ∀ (a : ℕ → ℝ) (r h : ℝ), 0 < r → 0 < h → (∀ i, 0 ≤ a i) →
      Summable (fun j : ℕ =>
        ∑' n : ℕ, a n * (n.choose j : ℝ) * r^(n-j) * h^j) →
      (∀ j : ℕ, Summable (fun n : ℕ => a n * (n.choose j : ℝ) * r^(n-j) * h^j)) →
      Summable (fun n : ℕ => a n * (r+h)^n)) := by
  intro a r h hr hh ha outer inner
  let F : ℕ × ℕ → ℝ := fun p =>
    a p.2 * (p.2.choose p.1 : ℝ) * r^(p.2-p.1) * h^p.1
  have pos : 0 ≤ F := by
    intro p
    have := ha p.2
    dsimp [F]
    positivity
  have joint : Summable F := (summable_prod_of_nonneg pos).mpr ⟨inner,outer⟩
  have rows := ((summable_prod_of_nonneg (f := fun p : ℕ × ℕ => F p.swap)
    (fun p => pos p.swap)).mp joint.prod_symm).2
  refine rows.congr ?_
  intro n
  change (∑' j : ℕ, a n * (n.choose j : ℝ) * r^(n-j) * h^j) = a n * (r+h)^n
  rw [tsum_eq_sum (s := Finset.range (n+1)),add_comm r h,add_pow,Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro j _
    ring
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp [Nat.choose_eq_zero_of_lt (show n < j by omega)]
