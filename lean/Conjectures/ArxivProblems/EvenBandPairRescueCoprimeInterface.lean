import Mathlib

theorem Conjectures.ArxivProblems.EvenBandPairRescueCoprimeInterface : (∀ t b d : ℕ, 0 < t → 2 ≤ b → b < d → (∀ L : Finset ℕ, (∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ 2 ^ (6 * t - 1) + 1 → ℓ ∈ L) → (∀ ℓ ∈ L, (1 + 3 ^ b + 3 ^ d) % ℓ ≠ 0) → Nat.Coprime (1 + 3 ^ b + 3 ^ d) (2 ^ (6 * t) + 2)) ∧ ((∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ 2 ^ (6 * t - 1) + 1 → (3 ^ b + 2) % ℓ ≠ 0) → Nat.Coprime (3 ^ b + 2) (2 ^ (6 * t) + 2)) ∧ ((∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ 2 ^ (6 * t - 1) + 1 → (2 * 3 ^ b + 1) % ℓ ≠ 0) → Nat.Coprime (2 * 3 ^ b + 1) (2 ^ (6 * t) + 2))) := by
  intro t b d ht hb hbd
  have h3 : ∀ x : ℕ, 3 ^ x % 2 = 1 := by
    intro x
    simp [Nat.pow_mod]
  have hkey : ∀ k : ℕ, k % 2 = 1 →
      (∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ 2 ^ (6 * t - 1) + 1 → k % ℓ ≠ 0) →
      Nat.Coprime k (2 ^ (6 * t) + 2) := by
    intro k hkodd hk
    apply Nat.coprime_of_dvd
    intro ℓ hℓ hℓk hℓN
    have hℓ2 : ℓ ≠ 2 := by
      rintro rfl
      obtain ⟨c, hc⟩ := hℓk
      omega
    have hNfact : 2 ^ (6 * t) + 2 = 2 * (2 ^ (6 * t - 1) + 1) := by
      have h6 : 6 * t = (6 * t - 1) + 1 := by omega
      conv_lhs => rw [h6, pow_succ]
      ring
    rw [hNfact] at hℓN
    rcases (Nat.Prime.dvd_mul hℓ).mp hℓN with h2 | hM
    · have hle : ℓ ≤ 2 := Nat.le_of_dvd (by norm_num) h2
      have hge : 2 ≤ ℓ := hℓ.two_le
      omega
    · exact hk ℓ hℓ hM (by
        obtain ⟨c, hc⟩ := hℓk
        rw [hc, Nat.mul_mod_right])
  refine ⟨?_, ?_, ?_⟩
  · intro L hcover hL
    apply hkey
    · have hb2 := h3 b
      have hd2 := h3 d
      omega
    · intro ℓ hℓ hM
      exact hL ℓ (hcover ℓ hℓ hM)
  · intro hk
    apply hkey _ _ hk
    have hb2 := h3 b
    omega
  · intro hk
    apply hkey _ _ hk
    have hb2 := h3 b
    omega
