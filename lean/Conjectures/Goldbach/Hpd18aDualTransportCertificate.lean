import Mathlib

theorem Conjectures.Goldbach.Hpd18aDualTransportCertificate : (∀ (m n : ℕ), (16496 = m + n ∧ n < 8310 ∧ Nat.Prime m ∧ n % 41 = 5 ∧ m < n ∧ 8190 < m ∧ Nat.Prime n ∧ m % 29 = 2 ∧ n - m = 78) → n % 41 = 5 ∧ Nat.Prime m ∧ n - m = 78 ∧ n < 8310 ∧ m % 29 = 2 ∧ Nat.Prime n ∧ 8190 < m ∧ 16496 = m + n ∧ m < n) := by
  rintro m n ⟨a,b,c,d,e,f,g,h,i⟩
  exact ⟨d,c,i,b,h,g,f,a,e⟩
