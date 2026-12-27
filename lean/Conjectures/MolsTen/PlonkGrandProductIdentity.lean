import Mathlib

theorem Conjectures.MolsTen.PlonkGrandProductIdentity : ∀ (n : ℕ) (a : Fin n → ℝ) (sigma : Fin n → Fin n), Function.Bijective sigma → (∀ i, a i ≠ 0) → ∏ i, a (sigma i) = ∏ i, a i ∧ (∏ i, a (sigma i)) / (∏ i, a i) = 1 ∧ ∏ i, (a i * a (sigma i)) = (∏ i, a i) ^ 2 := by
  intro n a sigma hsigma ha
  have hprod : ∏ i, a (sigma i) = ∏ i, a i :=
    Fintype.prod_bijective sigma hsigma (fun i => a (sigma i)) a
      (fun i => rfl)
  have hne : ∏ i, a i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => ha i)
  refine ⟨hprod, by rw [hprod]; exact div_self hne, ?_⟩
  rw [Finset.prod_mul_distrib, hprod]
  ring
