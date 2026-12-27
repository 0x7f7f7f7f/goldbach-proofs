import Mathlib

theorem Conjectures.Goldbach.B13NondividingResidueInnerCertificate : (∀ (n u v s c d : ℕ), Even n → 0 < n → 1 ≤ s → s ^ 2 < u * v → Nat.gcd u v ≤ s → u ≤ c → v ≤ c → ¬ d ∣ n → s ^ 2 < c * c ∧ Nat.gcd u v ≤ s ∧ u ≤ c ∧ v ≤ c ∧ 0 < u * v ∧ s < u * v ∧ (1 : ℝ) / 256 < 1 / 96 ∧ (1 : ℝ) / 96 < 111 / 256 ∧ (111 : ℝ) / 256 < 511 / 768 ∧ (511 : ℝ) / 768 < 2 / 3) := by
  intro n u v s c d hEven hn hs hinside hgcd hu hv hd
  have huv : u * v ≤ c * c := Nat.mul_le_mul hu hv
  exact ⟨lt_of_lt_of_le hinside huv, hgcd, hu, hv,
    lt_of_le_of_lt (Nat.zero_le _) hinside,
    lt_of_le_of_lt (Nat.le_self_pow (by norm_num) s) hinside,
    by norm_num, by norm_num, by norm_num, by norm_num⟩
