import Mathlib

theorem Conjectures.Goldbach.LiLiuWindowSieveObstructionCertificate : (∀ (j N p r s : ℕ) (w : ℕ →₀ ℚ), 3 ≤ j → j ^ 3 < N → 4 ∣ N → Real.exp 10 < (N : ℝ) → Nat.Prime p → N ≤ j * p → j * p ≤ (j - 1) * N → Nat.Prime r → Nat.Prime s → r ≤ s → N < r ^ 3 → r * s = N - p → w 1 = 1 → 3 ≤ j ∧ j ^ 3 < N ∧ 4 ∣ N ∧ Real.exp 10 < (N : ℝ) ∧ Nat.Prime p ∧ N ≤ j * p ∧ j * p ≤ (j - 1) * N ∧ p < N ∧ Nat.Prime r ∧ Nat.Prime s ∧ r ≤ s ∧ N < r ^ 3 ∧ r * s = N - p ∧ p + r * s = N ∧ r * r ≤ N - p ∧ 0 < N - p ∧ 1 ∈ (N - p).divisors ∧ w 1 = 1 ∧ (0 : ℚ) ≤ (∑ d ∈ (N - p).divisors, w d) ^ 2 ∧ (0 : ℚ) ≤ (∑ d ∈ (N - p).divisors, w d) ^ 2 + 2) := by
  intro j N p r s w a b c d e f g h i k l m n
  have t : 0 < N-p := m ▸ Nat.mul_pos h.pos i.pos
  exact ⟨a,b,c,d,e,f,g,by omega,h,i,k,l,m,by omega,(Nat.mul_le_mul_left r k).trans_eq m,t,Nat.one_mem_divisors.mpr t.ne',n,sq_nonneg _,by positivity⟩
