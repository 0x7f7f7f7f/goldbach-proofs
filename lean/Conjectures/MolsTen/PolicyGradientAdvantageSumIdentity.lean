import Mathlib

theorem Conjectures.MolsTen.PolicyGradientAdvantageSumIdentity : (∀ (n : ℕ) (pi Q : Fin n → ℝ) (V M : ℝ), (∀ i, 0 ≤ pi i) → ∑ i, pi i = 1 → V = ∑ i, pi i * Q i → (∀ i, Q i ≤ M) → ∑ i, pi i * (Q i - V) = 0 ∧ ∑ i, pi i * Q i = V ∧ V ≤ M ∧ ∑ i, pi i * (Q i - V) + V = ∑ i, pi i * Q i) := by
  intro n p Q V M hp sum hv hq
  have e : ∑ i, p i * (Q i - V) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum, one_mul, ← hv, sub_self]
  refine ⟨e,hv.symm,?_,by rw [e, zero_add, hv]⟩
  rw [hv]
  calc
    _ ≤ ∑ i, p i * M := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hq i) (hp i))
    _ = _ := by rw [← Finset.sum_mul, sum, one_mul]
