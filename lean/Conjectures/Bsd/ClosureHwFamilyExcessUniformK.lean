import Mathlib
import Conjectures.Bsd.ClosureHwFiniteFamilyUniformK

theorem Conjectures.Bsd.ClosureHwFamilyExcessUniformK : (∀ (ι : Type) (s : Finset ι) (reward cover charge debit N cost error : ι → ℝ) (C : ℝ), (∀ i ∈ s, 0 ≤ cost i + error i * cover i) → (∀ i ∈ s, reward i - cover i ≤ charge i * (1 + 30 / N i) - debit i + C * (cost i + error i * cover i)) → ∃ K : ℝ, 1 ≤ K ∧ K ≤ max 1 C ∧ (∀ i ∈ s, reward i - cover i ≤ charge i * (1 + 30 / N i) - debit i + K * (cost i + error i * cover i)) ∧ ∀ K' : ℝ, K ≤ K' → ∀ i ∈ s, reward i - cover i ≤ charge i * (1 + 30 / N i) - debit i + K' * (cost i + error i * cover i)) := by
  classical
  intro ι s reward cover charge debit N cost error C hnonneg hbound
  refine ⟨max 1 C, le_max_left 1 C, le_rfl, ?_, ?_⟩
  · intro i hi
    have h1 : C ≤ max 1 C := le_max_right 1 C
    have h2 : 0 ≤ cost i + error i * cover i := hnonneg i hi
    have h3 := hbound i hi
    nlinarith
  · intro K' hK' i hi
    have h1 : max 1 C ≤ K' := hK'
    have h2 : C ≤ K' := le_trans (le_max_right 1 C) h1
    have h3 : 0 ≤ cost i + error i * cover i := hnonneg i hi
    have h4 := hbound i hi
    nlinarith
