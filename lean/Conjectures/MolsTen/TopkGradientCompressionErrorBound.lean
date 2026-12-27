import Mathlib

theorem Conjectures.MolsTen.TopkGradientCompressionErrorBound : ∀ (n : ℕ) (g : Fin n → ℝ) (S : Finset (Fin n)) (eps : ℝ), 0 ≤ eps → ∑ i ∈ Sᶜ, (g i) ^ 2 ≤ eps * ∑ i, (g i) ^ 2 → ∑ i ∈ S, (g i) ^ 2 + ∑ i ∈ Sᶜ, (g i) ^ 2 = ∑ i, (g i) ^ 2 ∧ 0 ≤ ∑ i ∈ Sᶜ, (g i) ^ 2 ∧ ∑ i, (g i) ^ 2 - ∑ i ∈ S, (g i) ^ 2 = ∑ i ∈ Sᶜ, (g i) ^ 2 ∧ (1 - eps) * ∑ i, (g i) ^ 2 ≤ ∑ i ∈ S, (g i) ^ 2 := by
  intro n g S eps heps hcomp
  have hpart : ∑ i ∈ S, (g i) ^ 2 + ∑ i ∈ Sᶜ, (g i) ^ 2 =
      ∑ i, (g i) ^ 2 :=
    Finset.sum_add_sum_compl S (fun i => (g i) ^ 2)
  have hnonneg : 0 ≤ ∑ i ∈ Sᶜ, (g i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  refine ⟨hpart, hnonneg, by linarith, by
    have h := hcomp
    nlinarith [hpart, h]⟩
