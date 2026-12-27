import Mathlib

theorem Conjectures.MolsTen.LdaTopicWordDoubleCountingIdentity : ∀ (n k m : ℕ) (theta : Fin n → Fin k → ℝ) (phi : Fin k → Fin m → ℝ), (∀ i, ∑ t, theta i t = 1) → (∀ t, ∑ j, phi t j = 1) → (∀ i, ∑ j, ∑ t, theta i t * phi t j = 1) ∧ ∑ i, ∑ j, ∑ t, theta i t * phi t j = n ∧ ∑ j, ∑ i, ∑ t, theta i t * phi t j = n := by
  intro n k m theta phi htheta hphi
  have hdoc : ∀ i, ∑ j, ∑ t, theta i t * phi t j = 1 := by
    intro i
    calc ∑ j, ∑ t, theta i t * phi t j
        = ∑ t, ∑ j, theta i t * phi t j := Finset.sum_comm
      _ = ∑ t, theta i t := by
          apply Finset.sum_congr rfl
          intro t _
          rw [← Finset.mul_sum, hphi t, mul_one]
      _ = 1 := htheta i
  have htotal : ∑ i, ∑ j, ∑ t, theta i t * phi t j = n := by
    calc ∑ i, ∑ j, ∑ t, theta i t * phi t j
        = ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_congr rfl (fun i _ => hdoc i)
      _ = n := by simp
  refine ⟨hdoc, htotal, ?_⟩
  calc ∑ j, ∑ i, ∑ t, theta i t * phi t j
      = ∑ i, ∑ j, ∑ t, theta i t * phi t j := Finset.sum_comm
    _ = n := htotal
