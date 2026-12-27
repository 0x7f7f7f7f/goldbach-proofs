import Mathlib

theorem Conjectures.MolsTen.SinkhornScalingNormalizationIdentity : ∀ (n m : ℕ) (K : Fin n → Fin m → ℝ) (r : Fin n → ℝ), (∀ i j, 0 ≤ K i j) → (∀ i, ∑ j, K i j = r i) → (∀ i, 0 < r i) → (∀ i, ∑ j, K i j / r i = 1) ∧ ∑ i, ∑ j, K i j / r i = n ∧ ∑ j, ∑ i, K i j / r i = n ∧ (∀ i j, 0 ≤ K i j / r i) ∧ ∑ i, ∑ j, K i j = ∑ i, r i := by
  intro n m K r hK hrow hr
  have hnorm : ∀ i, ∑ j, K i j / r i = 1 := by
    intro i
    rw [← Finset.sum_div, hrow i]
    exact div_self (ne_of_gt (hr i))
  have htot : ∑ i, ∑ j, K i j / r i = n := by
    calc ∑ i, ∑ j, K i j / r i = ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_congr rfl (fun i _ => hnorm i)
      _ = n := by simp
  refine ⟨hnorm, htot, ?_, fun i j => div_nonneg (hK i j) (le_of_lt (hr i)), ?_⟩
  · calc ∑ j, ∑ i, K i j / r i = ∑ i, ∑ j, K i j / r i := Finset.sum_comm
      _ = n := htot
  · exact Finset.sum_congr rfl (fun i _ => hrow i)
