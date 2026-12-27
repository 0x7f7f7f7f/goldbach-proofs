import Mathlib
import Conjectures.Bsd.ClosureHwTwoColorUniformK

noncomputable section

theorem Conjectures.Bsd.ClosureHwExcessDenominatorUniformK : ∀ (r1 r2 cover charge debit N cost error δ E : ℝ), 0 < δ → δ ≤ cost + error * cover → 0 ≤ E → r1 - cover ≤ charge * (1 + 30 / N) - debit + E → r2 - cover ≤ charge * (1 + 30 / N) - debit + E → ∃ K : ℝ, 1 ≤ K ∧ K ≤ max 1 (E / δ) ∧ E ≤ K * (cost + error * cover) ∧ r1 - cover ≤ charge * (1 + 30 / N) - debit + K * (cost + error * cover) ∧ r2 - cover ≤ charge * (1 + 30 / N) - debit + K * (cost + error * cover) ∧ (∀ C : ℝ, E ≤ C * δ → r1 - cover ≤ charge * (1 + 30 / N) - debit + max 1 C * (cost + error * cover) ∧ r2 - cover ≤ charge * (1 + 30 / N) - debit + max 1 C * (cost + error * cover)) ∧ ∀ K' : ℝ, K ≤ K' → r1 - cover ≤ charge * (1 + 30 / N) - debit + K' * (cost + error * cover) ∧ r2 - cover ≤ charge * (1 + 30 / N) - debit + K' * (cost + error * cover) := by
  intro r1 r2 cover charge debit N cost error δ E hδ hden hE h1 h2
  have hdennn : 0 ≤ cost + error * cover := hδ.le.trans hden
  have hEδ : 0 ≤ E / δ := div_nonneg hE hδ.le
  have hkey : E ≤ max 1 (E / δ) * (cost + error * cover) := by
    calc E = (E / δ) * δ := by field_simp
      _ ≤ (E / δ) * (cost + error * cover) :=
          mul_le_mul_of_nonneg_left hden hEδ
      _ ≤ max 1 (E / δ) * (cost + error * cover) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hdennn
  refine ⟨max 1 (E / δ), le_max_left _ _, le_refl _, hkey,
    by linarith only [h1, hkey], by linarith only [h2, hkey], ?_, ?_⟩
  · intro C hC
    have hCnn : 0 ≤ max 1 C := by
      have h := le_max_left (1 : ℝ) C
      linarith only [h]
    have hEC : E ≤ max 1 C * (cost + error * cover) := by
      calc E ≤ C * δ := hC
        _ ≤ max 1 C * δ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le
        _ ≤ max 1 C * (cost + error * cover) :=
            mul_le_mul_of_nonneg_left hden hCnn
    exact ⟨by linarith only [h1, hEC], by linarith only [h2, hEC]⟩
  · intro K' hK'
    have hm := mul_le_mul_of_nonneg_right hK' hdennn
    exact ⟨by linarith only [h1, hkey, hm],
      by linarith only [h2, hkey, hm]⟩
