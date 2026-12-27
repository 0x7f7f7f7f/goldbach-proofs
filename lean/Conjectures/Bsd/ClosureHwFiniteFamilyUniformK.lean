import Mathlib
import Conjectures.Bsd.ClosureHwTwoColorUniformK

noncomputable section

theorem Conjectures.Bsd.ClosureHwFiniteFamilyUniformK : ∀ (ι : Type) (s : Finset ι) (reward cover charge debit N cost error Ki : ι → ℝ), (∀ i ∈ s, 0 ≤ cost i + error i * cover i) → (∀ i ∈ s, reward i - cover i ≤ charge i * (1 + 30 / N i) - debit i + Ki i * (cost i + error i * cover i)) → ∃ K : ℝ, 1 ≤ K ∧ (∀ i ∈ s, Ki i ≤ K) ∧ (∀ i ∈ s, reward i - cover i ≤ charge i * (1 + 30 / N i) - debit i + K * (cost i + error i * cover i)) ∧ ∀ K' : ℝ, K ≤ K' → ∀ i ∈ s, reward i - cover i ≤ charge i * (1 + 30 / N i) - debit i + K' * (cost i + error i * cover i) := by
  intro ι s reward cover charge debit N cost error Ki hden h
  have hex : ∀ t : Finset ι, ∃ K : ℝ, 1 ≤ K ∧ ∀ i ∈ t, Ki i ≤ K := by
    intro t
    classical
    induction t using Finset.induction with
    | empty => exact ⟨1, le_refl 1, by simp⟩
    | insert a s ha ih =>
        obtain ⟨K, hK1, hK⟩ := ih
        refine ⟨max K (Ki a), le_max_of_le_left hK1, ?_⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact le_max_right _ _
        · exact (hK i hi).trans (le_max_left _ _)
  obtain ⟨K, hK1, hK⟩ := hex s
  refine ⟨K, hK1, hK, ?_, ?_⟩
  · intro i hi
    have hm := mul_le_mul_of_nonneg_right (hK i hi) (hden i hi)
    linarith only [h i hi, hm]
  · intro K' hK' i hi
    have hm := mul_le_mul_of_nonneg_right ((hK i hi).trans hK') (hden i hi)
    linarith only [h i hi, hm]
