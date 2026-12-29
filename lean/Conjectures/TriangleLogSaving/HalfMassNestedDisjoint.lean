import Mathlib

theorem Conjectures.TriangleLogSaving.HalfMassNestedDisjoint : ∀ (D A B : Finset ℕ) (m : ℕ → ℝ), (∀ x ∈ D, 0 ≤ m x) → (∑ x ∈ D, if x ∈ A then -m x else m x) = 0 → (∑ x ∈ D, if x ∈ B then -m x else m x) = 0 → (A ⊆ B → ∀ i ∈ D, i ∈ B → i ∉ A → m i = 0) ∧ (Disjoint A B → ∀ i ∈ D, i ∉ A → i ∉ B → m i = 0) := by
  intro D A B m hm hA hB
  constructor
  · intro hsub i hi hiB hiA
    have hdiff : (∑ x ∈ D, if x ∈ A then -m x else m x) -
        (∑ x ∈ D, if x ∈ B then -m x else m x) =
        2 * ∑ x ∈ D.filter (fun x => x ∈ B ∧ x ∉ A), m x := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro x _
      by_cases hxA : x ∈ A
      · have hxB : x ∈ B := hsub hxA
        simp only [hxA, hxB, ite_true, ite_false, and_true, and_false,
          false_and, true_and, not_true_eq_false, not_false_eq_true]
        ring
      · by_cases hxB : x ∈ B
        · simp only [hxA, hxB, ite_true, ite_false, and_true, and_false,
          false_and, true_and, not_true_eq_false, not_false_eq_true]
          ring
        · simp only [hxA, hxB, ite_true, ite_false, and_true, and_false,
          false_and, true_and, not_true_eq_false, not_false_eq_true]
          ring
    rw [hA, hB] at hdiff
    have hsum0 : ∑ x ∈ D.filter (fun x => x ∈ B ∧ x ∉ A), m x = 0 := by
      linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun x hx => hm x (Finset.mem_filter.mp hx).1)).mp hsum0
    exact hall i (Finset.mem_filter.mpr ⟨hi, hiB, hiA⟩)
  · intro hdisj i hi hiA hiB
    have hsum : (∑ x ∈ D, if x ∈ A then -m x else m x) +
        (∑ x ∈ D, if x ∈ B then -m x else m x) =
        2 * ∑ x ∈ D.filter (fun x => x ∉ A ∧ x ∉ B), m x := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro x _
      by_cases hxA : x ∈ A
      · have hxB : x ∉ B := fun h => (Finset.disjoint_left.mp hdisj hxA) h
        simp only [hxA, hxB, ite_true, ite_false, and_true, and_false,
          false_and, true_and, not_true_eq_false, not_false_eq_true]
        ring
      · by_cases hxB : x ∈ B
        · simp only [hxA, hxB, ite_true, ite_false, and_true, and_false,
          false_and, true_and, not_true_eq_false, not_false_eq_true]
          ring
        · simp only [hxA, hxB, ite_true, ite_false, and_true, and_false,
          false_and, true_and, not_true_eq_false, not_false_eq_true]
          ring
    rw [hA, hB] at hsum
    have hsum0 : ∑ x ∈ D.filter (fun x => x ∉ A ∧ x ∉ B), m x = 0 := by
      linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun x hx => hm x (Finset.mem_filter.mp hx).1)).mp hsum0
    exact hall i (Finset.mem_filter.mpr ⟨hi, hiA, hiB⟩)
