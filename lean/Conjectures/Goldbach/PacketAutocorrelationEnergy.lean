import Mathlib

theorem Conjectures.Goldbach.PacketAutocorrelationEnergy : (by
  classical
  exact let w := fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0
    let low := fun n k : ℕ => if k ^ 3 ≤ n then w k else 0
    let high := fun n k : ℕ => w k - low n k
    let A := fun n h : ℕ => fun a : ℕ → ℝ =>
      ∑ k ∈ Finset.range (n + 1 - h), a k * a (k + h)
    ∀ n h : ℕ, A n h (high n) ≤ A n 0 (high n)) := by
  intro w low high A n h
  have ha : ∀ k : ℕ, 0 ≤ high n k := by
    intro k
    by_cases hk : k ^ 3 ≤ n
    · show 0 ≤ w k - low n k
      simp [low, hk]
    · show 0 ≤ w k - low n k
      simp only [low, hk, if_false, sub_zero]
      by_cases hp : Nat.Prime k
      · simp only [w, hp, if_true]
        exact Real.log_nonneg (by exact_mod_cast hp.one_le)
      · simp [w, hp]
  show (∑ k ∈ Finset.range (n + 1 - h), high n k * high n (k + h)) ≤
    ∑ k ∈ Finset.range (n + 1 - 0), high n k * high n (k + 0)
  simp only [Nat.sub_zero, add_zero]
  set a := high n with ha'
  set T := ∑ k ∈ Finset.range (n + 1), a k ^ 2 with hT
  have hRhs : (∑ k ∈ Finset.range (n + 1), a k * a k) = T := by
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_two]
  rw [hRhs]
  by_cases hh : h ≤ n + 1
  · have hfirst : (∑ k ∈ Finset.range (n + 1 - h), a k ^ 2) ≤ T := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        simp only [Finset.mem_range] at hk ⊢
        omega
      · intro k _ _
        exact sq_nonneg (a k)
    have hsecond : (∑ k ∈ Finset.range (n + 1 - h), a (k + h) ^ 2) ≤ T := by
      have heq : (∑ k ∈ Finset.range (n + 1 - h), a (k + h) ^ 2) =
          ∑ j ∈ Finset.Ico h (h + (n + 1 - h)), a j ^ 2 := by
        rw [Finset.sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_cancel_left]
        apply Finset.sum_congr rfl
        intro k _
        rw [add_comm h k]
      rw [heq]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢
        omega
      · intro k _ _
        exact sq_nonneg (a k)
    have hAM : (∑ k ∈ Finset.range (n + 1 - h), a k * a (k + h)) ≤
        (∑ k ∈ Finset.range (n + 1 - h), a k ^ 2) / 2 +
          (∑ k ∈ Finset.range (n + 1 - h), a (k + h) ^ 2) / 2 := by
      have hterm : ∀ k ∈ Finset.range (n + 1 - h),
          a k * a (k + h) ≤ a k ^ 2 / 2 + a (k + h) ^ 2 / 2 := by
        intro k _
        nlinarith [sq_nonneg (a k - a (k + h))]
      calc (∑ k ∈ Finset.range (n + 1 - h), a k * a (k + h))
          ≤ ∑ k ∈ Finset.range (n + 1 - h),
              (a k ^ 2 / 2 + a (k + h) ^ 2 / 2) :=
            Finset.sum_le_sum hterm
        _ = (∑ k ∈ Finset.range (n + 1 - h), a k ^ 2) / 2 +
              (∑ k ∈ Finset.range (n + 1 - h), a (k + h) ^ 2) / 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div]
    linarith
  · have hempty : n + 1 - h = 0 := by omega
    rw [hempty]
    simp only [Finset.range_zero, Finset.sum_empty]
    rw [hT]
    exact Finset.sum_nonneg (fun k _ => sq_nonneg (a k))
