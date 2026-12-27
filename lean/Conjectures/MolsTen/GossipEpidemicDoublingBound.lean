import Mathlib

theorem Conjectures.MolsTen.GossipEpidemicDoublingBound : ∀ (n : ℕ) (s : ℕ → ℕ), 1 ≤ s 0 → (∀ t, s t ≤ n) → (∀ t, min n (2 * s t) ≤ s (t + 1)) → ∀ t, min n (2 ^ t) ≤ s t ∧ s t ≤ n ∧ s t ≤ s (t + 1) := by
  intro n s hs0 hcap hrec t
  have hmain : ∀ t, min n (2 ^ t) ≤ s t := by
    intro t
    induction t with
    | zero =>
      simp only [pow_zero]
      omega
    | succ t ih =>
      have h1 : min n (2 * min n (2 ^ t)) ≤ s (t + 1) :=
        le_trans (by
          apply min_le_min le_rfl
          exact Nat.mul_le_mul_left 2 ih) (hrec t)
      have h2 : min n (2 ^ (t + 1)) ≤ min n (2 * min n (2 ^ t)) := by
        rw [pow_succ]
        rcases le_total n (2 ^ t) with h | h
        · rw [min_eq_left h]
          omega
        · rw [min_eq_right h]
          apply min_le_min le_rfl
          omega
      exact le_trans h2 h1
  refine ⟨hmain t, hcap t, ?_⟩
  have h := hrec t
  have hc := hcap t
  omega
