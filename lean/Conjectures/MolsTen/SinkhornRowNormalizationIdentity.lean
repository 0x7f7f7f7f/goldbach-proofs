import Mathlib

theorem Conjectures.MolsTen.SinkhornRowNormalizationIdentity : ∀ (m n : ℕ) (K : Fin m → Fin n → ℝ), 0 < n → (∀ i j, 0 < K i j) → ∀ i, ∑ j, K i j / (∑ j, K i j) = 1 ∧ (∀ j, 0 < K i j / (∑ j, K i j)) ∧ (∀ j, K i j / (∑ j, K i j) ≤ 1) := by
  intro m n K hn hK i
  have hsum : (0 : ℝ) < ∑ j, K i j :=
    Finset.sum_pos (fun j _ => hK i j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨by rw [← Finset.sum_div]; exact div_self (ne_of_gt hsum),
    fun j => div_pos (hK i j) hsum, fun j => ?_⟩
  rw [div_le_one hsum]
  exact Finset.single_le_sum (fun j _ => (hK i j).le) (Finset.mem_univ j)
