import Mathlib

theorem Conjectures.MolsTen.TokenBucketRateLimiterCertificate : ∀ (n : ℕ) (b : ℕ → ℝ) (C r : ℝ), 0 ≤ r → b 0 ≤ C → (∀ k, k < n → b (k + 1) ≤ min C (b k + r)) → b n ≤ C ∧ b n ≤ b 0 + n * r ∧ (∀ m : ℕ, m ≤ n → b m ≤ C) ∧ (∀ m : ℕ, m ≤ n → b m ≤ b 0 + m * r) := by
  intro n b C r hr hb0 hrec
  have hcap : ∀ m : ℕ, m ≤ n → b m ≤ C := by
    intro m
    induction m with
    | zero => intro _; exact hb0
    | succ m ih =>
      intro hm
      have hmn : m < n := by omega
      exact le_trans (hrec m hmn) (min_le_left C (b m + r))
  have hgrowth : ∀ m : ℕ, m ≤ n → b m ≤ b 0 + m * r := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hmn : m < n := by omega
      have h1 : b (m + 1) ≤ b m + r :=
        le_trans (hrec m hmn) (min_le_right C (b m + r))
      have h2 := ih (le_of_lt hmn)
      push_cast
      linarith
  exact ⟨hcap n le_rfl, hgrowth n le_rfl, hcap, hgrowth⟩
