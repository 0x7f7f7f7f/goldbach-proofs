import Mathlib

theorem Conjectures.MolsTen.LabelSmoothingDistributionIdentity : ∀ (n : ℕ) (p : Fin n → ℝ) (ε : ℝ), 0 < n → 0 ≤ ε → ε ≤ 1 → (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → ∑ i, ((1 - ε) * p i + ε / n) = 1 ∧ (∀ i, ε / n ≤ (1 - ε) * p i + ε / n) ∧ (∀ i, (1 - ε) * p i + ε / n ≤ (1 - ε) + ε / n) ∧ (∀ i, p i ≤ 1) := by
  intro n p ε hn hε0 hε1 hp hp1
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
  have hple : ∀ i, p i ≤ 1 := by
    intro i
    have h := Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
    rwa [hp1] at h
  refine ⟨?_, fun i => by
    have h := mul_nonneg (show (0 : ℝ) ≤ 1 - ε by linarith) (hp i)
    linarith, fun i => by
    have h := mul_le_mul_of_nonneg_left (hple i)
      (show (0 : ℝ) ≤ 1 - ε by linarith)
    linarith, hple⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp1,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring
