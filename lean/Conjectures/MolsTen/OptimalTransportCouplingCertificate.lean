import Mathlib

theorem Conjectures.MolsTen.OptimalTransportCouplingCertificate : ∀ (m n : ℕ) (π : Fin m → Fin n → ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) (c : Fin m → Fin n → ℝ) (C : ℝ), (∀ i j, 0 ≤ π i j) → (∀ i, ∑ j, π i j = p i) → (∀ j, ∑ i, π i j = q j) → ∑ i, p i = 1 → (∀ i j, c i j ≤ C) → ∑ j, q j = 1 ∧ ∑ i, ∑ j, π i j = 1 ∧ ∑ i, ∑ j, π i j * c i j ≤ C ∧ (∀ i j, π i j ≤ p i) ∧ (∀ i j, π i j ≤ q j) ∧ (∀ i, p i ≤ 1) := by
  intro m n π p q c C hπ hp hq hp1 hc
  have htotal : ∑ i, ∑ j, π i j = 1 := by
    rw [Finset.sum_congr rfl (fun i _ => hp i), hp1]
  have hq1 : ∑ j, q j = 1 := by
    rw [← Finset.sum_congr rfl (fun j _ => hq j), ← Finset.sum_comm]
    exact htotal
  have hpnn : ∀ i, 0 ≤ p i := fun i => by
    rw [← hp i]
    exact Finset.sum_nonneg fun j _ => hπ i j
  refine ⟨hq1, htotal, ?_,
    fun i j => by
      rw [← hp i]
      exact Finset.single_le_sum (fun j _ => hπ i j) (Finset.mem_univ j),
    fun i j => by
      rw [← hq j]
      exact Finset.single_le_sum (fun i _ => hπ i j) (Finset.mem_univ i),
    fun i => by
      have h := Finset.single_le_sum (fun i _ => hpnn i) (Finset.mem_univ i)
      rwa [hp1] at h⟩
  calc ∑ i, ∑ j, π i j * c i j ≤ ∑ i, ∑ j, π i j * C :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hc i j) (hπ i j)
    _ = C := by
        have hC : ∑ i, ∑ j, π i j * C = (∑ i, ∑ j, π i j) * C := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
        rw [hC, htotal, one_mul]
