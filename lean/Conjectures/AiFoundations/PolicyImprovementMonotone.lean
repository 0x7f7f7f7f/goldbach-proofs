import Mathlib

theorem Conjectures.AiFoundations.PolicyImprovementMonotone : (∀ (n : ℕ) (p : Fin n → Bool → Fin n → ℝ) (r : Fin n → Bool → ℝ) (d : ℝ), 0 ≤ d → d < 1 → (∀ i a j, 0 ≤ p i a j) → (∀ i a, ∑ j, p i a j = 1) → ∀ (P Q : Fin n → Bool) (V W : Fin n → ℝ), (∀ i, V i = r i (P i) + d * ∑ j, p i (P i) j * V j) → (∀ i, W i = r i (Q i) + d * ∑ j, p i (Q i) j * W j) → (∀ i, V i ≤ r i (Q i) + d * ∑ j, p i (Q i) j * V j) → ∀ i, V i ≤ W i) := by
  intro n p r d hd hd' hp hs P Q V W _ hw h i
  obtain ⟨m,_,hm⟩ := Finset.exists_max_image Finset.univ (fun j => V j - W j)
    ⟨i,Finset.mem_univ i⟩
  have t : ∑ j, p m (Q m) j * V j ≤ (∑ j, p m (Q m) j * W j) + (V m - W m) := by
    apply sub_le_iff_le_add'.mp
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j, p m (Q m) j * (V m - W m) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left (hm j hj) (hp _ _ _)
      _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
  by_contra! e
  have gap : 0 < V m - W m := (sub_pos.mpr e).trans_le (hm i (Finset.mem_univ i))
  nlinarith only [mul_le_mul_of_nonneg_left t hd, hw m, h m, mul_pos (sub_pos.mpr hd') gap]
