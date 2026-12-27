import Mathlib

theorem Conjectures.MolsTen.FountainCodeDegreeDistributionIdentity : ∀ (n : ℕ) (w d : Fin n → ℝ) (m M : ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → (∀ i, m ≤ d i) → (∀ i, d i ≤ M) → m ≤ ∑ i, w i * d i ∧ ∑ i, w i * d i ≤ M ∧ ∑ i, w i * (d i - ∑ j, w j * d j) ^ 2 = ∑ i, w i * d i ^ 2 - (∑ i, w i * d i) ^ 2 := by
  intro n w d m M hw hw1 hdm hdM
  set E := ∑ i, w i * d i with hE
  have hlow : m ≤ E := by
    calc m = ∑ i, w i * m := by
          rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ E := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hdm i) (hw i)
  have hhigh : E ≤ M := by
    calc E ≤ ∑ i, w i * M := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hdM i) (hw i)
      _ = M := by rw [← Finset.sum_mul, hw1, one_mul]
  have hvar : ∑ i, w i * (d i - E) ^ 2
      = ∑ i, w i * d i ^ 2 - E ^ 2 := by
    have hpoint : ∀ i : Fin n, w i * (d i - E) ^ 2
        = w i * d i ^ 2 - 2 * E * (w i * d i) + E ^ 2 * w i :=
      fun i => by ring
    rw [Finset.sum_congr rfl (fun i _ => hpoint i),
      Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hw1]
    simp [hE]
    ring
  exact ⟨hlow, hhigh, hvar⟩
