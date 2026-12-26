import Mathlib

theorem Conjectures.MolsTen.SirConservationIdentity : ∀ (n : ℕ) (s i r : ℕ → ℝ) (β γ N : ℝ), (∀ k, s (k + 1) = s k - β * s k * i k / N) → (∀ k, i (k + 1) = i k + β * s k * i k / N - γ * i k) → (∀ k, r (k + 1) = r k + γ * i k) → s n + i n + r n = s 0 + i 0 + r 0 ∧ s 0 - s n = ∑ k ∈ Finset.range n, β * s k * i k / N ∧ r n - r 0 = ∑ k ∈ Finset.range n, γ * i k := by
  intro n s i r β γ N hs hi hr
  have htotal : ∀ m : ℕ, s m + i m + r m = s 0 + i 0 + r 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [hs m, hi m, hr m]
      linarith [ih]
  have hsum_s : ∀ m : ℕ, s 0 - s m
      = ∑ k ∈ Finset.range m, β * s k * i k / N := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih, hs m]
      ring
  have hsum_r : ∀ m : ℕ, r m - r 0
      = ∑ k ∈ Finset.range m, γ * i k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih, hr m]
      ring
  exact ⟨htotal n, hsum_s n, hsum_r n⟩
