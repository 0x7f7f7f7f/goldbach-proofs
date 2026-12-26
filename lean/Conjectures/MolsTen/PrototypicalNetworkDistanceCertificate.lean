import Mathlib

theorem Conjectures.MolsTen.PrototypicalNetworkDistanceCertificate : ∀ (n : ℕ) (x c d : Fin n → ℝ), ∑ i, (x i - c i) ^ 2 = ∑ i, x i ^ 2 - 2 * ∑ i, x i * c i + ∑ i, c i ^ 2 ∧ 0 ≤ ∑ i, (x i - c i) ^ 2 ∧ (∑ i, (x i - c i) ^ 2 ≤ ∑ i, (x i - d i) ^ 2 → 2 * ∑ i, x i * (d i - c i) ≤ ∑ i, d i ^ 2 - ∑ i, c i ^ 2) := by
  intro n x c d
  have hexpand : ∀ y : Fin n → ℝ, ∑ i, (x i - y i) ^ 2
      = ∑ i, x i ^ 2 - 2 * ∑ i, x i * y i + ∑ i, y i ^ 2 := by
    intro y
    have hpoint : ∀ i : Fin n, (x i - y i) ^ 2
        = x i ^ 2 - 2 * (x i * y i) + y i ^ 2 := fun i => by ring
    rw [Finset.sum_congr rfl (fun i _ => hpoint i),
      Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  have hcross : ∑ i, x i * (d i - c i)
      = ∑ i, x i * d i - ∑ i, x i * c i := by
    have hpoint : ∀ i : Fin n, x i * (d i - c i)
        = x i * d i - x i * c i := fun i => by ring
    rw [Finset.sum_congr rfl (fun i _ => hpoint i),
      Finset.sum_sub_distrib]
  refine ⟨hexpand c,
    Finset.sum_nonneg fun i _ => sq_nonneg _, fun hle => ?_⟩
  rw [hexpand c, hexpand d] at hle
  rw [hcross]
  linarith [hle]
