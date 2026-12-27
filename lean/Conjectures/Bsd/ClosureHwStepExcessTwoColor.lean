import Mathlib
import Conjectures.Bsd.ClosureHwTwoColorUniformK

noncomputable section

theorem Conjectures.Bsd.ClosureHwStepExcessTwoColor : ∀ (ι : Type) (s : Finset ι) (e1 e2 denom : ι → ℝ) (r1 r2 cover charge debit N cost error C : ℝ), 0 ≤ C → (∀ i ∈ s, 0 ≤ denom i) → (∀ i ∈ s, e1 i ≤ C * denom i) → (∀ i ∈ s, e2 i ≤ C * denom i) → (∑ i ∈ s, denom i) ≤ cost + error * cover → r1 - cover ≤ charge * (1 + 30 / N) - debit + ∑ i ∈ s, e1 i → r2 - cover ≤ charge * (1 + 30 / N) - debit + ∑ i ∈ s, e2 i → ∃ K : ℝ, 1 ≤ K ∧ K ≤ max 1 C ∧ (∑ i ∈ s, e1 i) ≤ C * (cost + error * cover) ∧ (∑ i ∈ s, e2 i) ≤ C * (cost + error * cover) ∧ r1 - cover ≤ charge * (1 + 30 / N) - debit + K * (cost + error * cover) ∧ r2 - cover ≤ charge * (1 + 30 / N) - debit + K * (cost + error * cover) ∧ ∀ K' : ℝ, K ≤ K' → r1 - cover ≤ charge * (1 + 30 / N) - debit + K' * (cost + error * cover) ∧ r2 - cover ≤ charge * (1 + 30 / N) - debit + K' * (cost + error * cover) := by
  intro ι s e1 e2 denom r1 r2 cover charge debit N cost error C hC hden he1 he2 hsum h1 h2
  have hdennn : 0 ≤ cost + error * cover :=
    (Finset.sum_nonneg hden).trans hsum
  have hagg : ∀ e : ι → ℝ, (∀ i ∈ s, e i ≤ C * denom i) →
      (∑ i ∈ s, e i) ≤ C * (cost + error * cover) := by
    intro e he
    calc (∑ i ∈ s, e i) ≤ ∑ i ∈ s, C * denom i :=
          Finset.sum_le_sum he
      _ = C * ∑ i ∈ s, denom i := by rw [Finset.mul_sum]
      _ ≤ C * (cost + error * cover) :=
          mul_le_mul_of_nonneg_left hsum hC
  have ha1 := hagg e1 he1
  have ha2 := hagg e2 he2
  have hm := mul_le_mul_of_nonneg_right (le_max_right 1 C) hdennn
  refine ⟨max 1 C, le_max_left _ _, le_refl _, ha1, ha2,
    by linarith only [h1, ha1, hm], by linarith only [h2, ha2, hm], ?_⟩
  intro K' hK'
  have hm' := mul_le_mul_of_nonneg_right hK' hdennn
  exact ⟨by linarith only [h1, ha1, hm, hm'],
    by linarith only [h2, ha2, hm, hm']⟩
